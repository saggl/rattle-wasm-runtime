(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith ZArith Relations.Relation_Operators.
From Wasm Require Import datatypes operations opsem interpreter_func.
From Proof Require Import FunctionBridge SegmentPlacement Instantiation GlobalValues
  StoreViews LinkedStores GlobalWrites MemoryWrites MemoryLoads.
Import ListNotations interpreter_func.EmptyHost.

(* Global values change during execution. Their types and the functions
   in the linked store remain fixed across every call. *)
Definition declaration g := Build_global_type (g_mut g) (typeof (g_val g)).
Definition layout (s : store_record) := (s_funcs s, map declaration (s_globals s)).

Lemma decode_global v : of_word (typeof v) (GlobalValues.word v) = v.
Proof.
  destruct v as [x|x|x|x].
  - change (VAL_int32 (Wasm_int.Int32.repr (Z.of_nat (Z.to_nat (Wasm_int.Int32.unsigned x)))) =
      VAL_int32 x).
    rewrite Z2Nat.id, Wasm_int.Int32.repr_unsigned; [reflexivity|apply Wasm_int.Int32.unsigned_range].
  - cbn [of_word typeof GlobalValues.word].
    rewrite Z2Nat.id, Wasm_int.Int64.repr_unsigned; [reflexivity|apply Wasm_int.Int64.unsigned_range].
  - cbn [of_word typeof GlobalValues.word].
    rewrite Z2Nat.id, Integers.Int.repr_unsigned, Floats.Float32.of_to_bits;
      [reflexivity|apply Integers.Int.unsigned_range].
  - cbn [of_word typeof GlobalValues.word].
    rewrite Z2Nat.id, Integers.Int64.repr_unsigned, Floats.Float.of_to_bits;
      [reflexivity|apply Integers.Int64.unsigned_range].
Qed.

Lemma assign_layout (s : store_record) k v :
  nth_error (snd (layout s)) k = Some (Build_global_type MUT_mut (typeof v)) ->
  layout (assign s k v) = layout s.
Proof.
  unfold layout, assign. cbn [s_funcs s_globals snd]. intros hit. f_equal.
  remember (s_globals s) as gs. clear Heqgs s. revert gs hit.
  induction k as [|k ih]; intros [|g gs] hit; try discriminate.
  - injection hit as m t. cbn [map StoreViews.set]. unfold declaration. now rewrite m,t.
  - cbn [map StoreViews.set]. f_equal. apply ih. exact hit.
Qed.

(* On a trap the current store is retained. A successful instruction
   replaces just its operands and opcode, keeping the rest of the stack. *)
Definition outcome := option (state * list basic_instruction).

Inductive operation (decls : list global_type) (f : frame) (st : state) : list basic_instruction -> outcome -> Prop :=
| read_memory i size pages k op t packed align off :
    access_at op (BI_load t packed) ->
    nth_error (inst_memory (f_inst f)) 0 = Some i ->
    nth_error (memories st) i = Some (size,pages) ->
    let start := effective k off in
    let x := raw_word pages start (width op) in
    let result := extend (width op) (result_bits op) (signed_load op) x in
    (* Only continue with the reference result when extension preserves it. *)
    (start + width op <= size -> result = x) ->
    operation decls f st [BI_const (VAL_int32 k); BI_load t packed align off]
      (if Nat.leb (start + width op) size
       then Some (st,[BI_const (of_word t result)]) else None)
| write_memory i size pages k v t packed align off :
    types_agree t v = true ->
    nth_error (inst_memory (f_inst f)) 0 = Some i ->
    nth_error (memories st) i = Some (size,pages) ->
    let start := effective k off in
    let n := access_width t packed in
    let updated := StoreViews.write_bytes pages start (map octet (payload n v)) in
    operation decls f st [BI_const (VAL_int32 k); BI_const v; BI_store t packed align off]
      (if Nat.leb (start + n) size then
        Some (State (globals st) (StoreViews.set (memories st) i (size,updated))
          (histories st),[]) else None)
| calculate t op a b :
    is_int_t t = true -> types_agree t a = true -> types_agree t b = true ->
    operation decls f st [BI_const a; BI_const b; BI_binop t (Binop_i op)]
      (option_map (fun v => (st,[BI_const v])) (app_binop (Binop_i op) a b))
| get_global j k m t x :
    nth_error (inst_globs (f_inst f)) j = Some k ->
    nth_error decls k = Some (Build_global_type m t) ->
    nth_error (globals st) k = Some x ->
    operation decls f st [BI_get_global j] (Some (st,[BI_const (of_word t x)]))
| set_global j k v :
    nth_error (inst_globs (f_inst f)) j = Some k ->
    nth_error decls k = Some (Build_global_type MUT_mut (typeof v)) ->
    operation decls f st [BI_const v; BI_set_global j] (Some (written st k v,[]))
| get_local j v :
    nth_error (f_locs f) j = Some v ->
    operation decls f st [BI_get_local j] (Some (st,[BI_const v]))
| drop_value v :
    operation decls f st [BI_const v; BI_drop] (Some (st,[]))
| skip :
    operation decls f st [BI_nop] (Some (st,[]))
| unreachable :
    operation decls f st [BI_unreachable] None.

Lemma operation_step bases st s f code out :
  agrees bases st s -> operation (snd (layout s)) f st code out ->
  match out with
  | Some (next,values) => exists after, agrees bases next after /\ layout after = layout s /\
      reduce (host_instance:=host_instance) tt s f (to_e_list code) tt after f (to_e_list values)
  | None => reduce (host_instance:=host_instance) tt s f (to_e_list code) tt s f [AI_trap]
  end.
Proof.
  intros same step. destruct step as
    [i size pages k op t packed align off row index image start x result unchanged|
     i size pages k v t packed align off typed index image start n updated|
     t op a b integer left right|j k m t x index decl raw|j k v index decl|
     j v arg|v| |].
  - pose proof (execute_load _ _ _ f _ _ _ k _ _ _ align off same row index image) as load.
    cbn zeta in load. fold start in load. fold x in load.
    destruct (Nat.leb _ _) eqn:ok; [|exact load].
    exists s. split; [exact same|]. split; [reflexivity|]. rewrite unchanged by now apply Nat.leb_le. exact (proj1 load).
  - pose proof (execute_store _ _ _ f _ _ _ k v t packed align off same typed index image) as store.
    cbn zeta in store. fold start n in store.
    destruct (Nat.leb _ _) eqn:ok; [|exact store].
    destruct store as [ms [step post]]. exists (upd_s_mem s ms). auto.
  - destruct (app_binop (Binop_i op) a b) as [v|] eqn:computed.
    + exists s. split; [exact same|]. split; [reflexivity|]. apply r_simple. now apply rs_binop_success.
    + apply r_simple. now apply rs_binop_failure.
  - exists s. split; [exact same|]. split; [reflexivity|].
    rewrite (proj1 same) in raw. unfold GlobalValues.words in raw.
    unfold layout in decl. cbn [snd] in decl.
    rewrite nth_error_map in decl, raw.
    destruct (nth_error (s_globals s) k) as [g|] eqn:hit; [|discriminate].
    cbn [option_map declaration] in decl, raw. injection decl as <- <-. injection raw as <-.
    rewrite decode_global. apply r_get_global. unfold sglob_val, sglob, sglob_ind. rewrite index. cbn [option_bind]. now rewrite hit.
  - unfold layout in decl. cbn [snd] in decl.
    pose proof decl as hit. rewrite nth_error_map in hit.
    destruct (nth_error (s_globals s) k) as [[m old]|] eqn:current; [|discriminate].
    cbn [option_map declaration g_mut g_val] in hit. injection hit as -> _.
    exists (assign s k v). split; [now apply assign_agrees|].
    split; [now apply assign_layout|]. apply r_set_global. eapply assign_update; eassumption.
  - exists s. split; [exact same|]. split; [reflexivity|]. now apply r_get_local.
  - exists s. split; [exact same|]. split; [reflexivity|]. apply r_simple, rs_drop.
  - exists s. split; [exact same|]. split; [reflexivity|]. apply r_simple, rs_nop.
  - apply r_simple, rs_unreachable.
Qed.

Definition surround stack code rest := map BI_const stack ++ code ++ rest.

Lemma surround_code stack code rest :
  lfill (LH_base stack (to_e_list rest)) (to_e_list code) =
    to_e_list (surround stack code rest).
Proof.
  unfold surround. induction stack as [|v stack ih].
  - induction code as [|op code ih]; [reflexivity|].
    exact (f_equal (cons (AI_basic op)) ih).
  - exact (f_equal (cons (v_to_e v)) ih).
Qed.

(* In particular, adding any two words wraps at the destination width.
   The natural-number sum can be formed before either operand is masked. *)
Lemma addition decls f st t x y :
  is_int_t t = true ->
  operation decls f st [BI_const (of_word t x); BI_const (of_word t y); BI_binop t (Binop_i BOI_add)]
    (Some (st,[BI_const (of_word t (x+y))])).
Proof.
  intros integer.
  assert (forall z, types_agree t (of_word t z) = true) as typed by (destruct t; reflexivity).
  pose proof (calculate decls f st t BOI_add _ _ integer (typed x) (typed y)) as add.
  enough (app_binop (Binop_i BOI_add) (of_word t x) (of_word t y) =
    Some (of_word t (x+y))) as sum by (rewrite sum in add; exact add).
  unfold of_word. rewrite Nat2Z.inj_add.
  destruct t; try discriminate.
  - change (Some (VAL_int32 (Wasm_int.Int32.add (Wasm_int.Int32.repr (Z.of_nat x))
      (Wasm_int.Int32.repr (Z.of_nat y)))) =
      Some (VAL_int32 (Wasm_int.Int32.repr (Z.of_nat x + Z.of_nat y)))).
    f_equal. f_equal. symmetry. unfold Wasm_int.Int32.add.
    apply Wasm_int.Int32.eqm_samerepr, Wasm_int.Int32.eqm_add; apply Wasm_int.Int32.eqm_unsigned_repr.
  - change (Some (VAL_int64 (Wasm_int.Int64.add (Wasm_int.Int64.repr (Z.of_nat x))
      (Wasm_int.Int64.repr (Z.of_nat y)))) =
      Some (VAL_int64 (Wasm_int.Int64.repr (Z.of_nat x + Z.of_nat y)))).
    f_equal. f_equal. symmetry. unfold Wasm_int.Int64.add.
    apply Wasm_int.Int64.eqm_samerepr, Wasm_int.Int64.eqm_add; apply Wasm_int.Int64.eqm_unsigned_repr.
Qed.
