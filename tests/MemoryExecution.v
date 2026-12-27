(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith ZArith Relations.Relation_Operators.
From Wasm Require Import datatypes operations opsem interpreter_func.
From Proof Require Import FunctionBridge SegmentPlacement Instantiation GlobalValues
  StoreViews LinkedStores GlobalWrites MemoryWrites MemoryLoads MemoryGrowth Truncation.
Import ListNotations interpreter_func.EmptyHost.

(* Calls preserve global types, code, tables and memory limits. Indirect
   calls use only table entries, but later imports also check the maximum. *)
Definition declaration g := Build_global_type (g_mut g) (typeof (g_val g)).
Record environment := Environment {
  functions_of : list function_closure;
  declarations : list global_type;
  tables_of : list tableinst;
  memory_limits : list (Integers.Byte.int * option BinNums.N)
}.
Definition layout (s : store_record) :=
  Environment (s_funcs s) (map declaration (s_globals s)) (s_tables s) (limits (s_mems s)).
Definition slots_of env := map table_data (tables_of env).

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
  nth_error (declarations (layout s)) k = Some (Build_global_type MUT_mut (typeof v)) ->
  layout (assign s k v) = layout s.
Proof.
  unfold layout, assign. cbn [s_funcs s_globals declarations s_tables s_mems]. intros hit. f_equal.
  remember (s_globals s) as gs. clear Heqgs s. revert gs hit.
  induction k as [|k ih]; intros [|g gs] hit; try discriminate.
  - injection hit as m t. cbn [map StoreViews.set]. unfold declaration. now rewrite m,t.
  - cbn [map StoreViews.set]. f_equal. apply ih. exact hit.
Qed.

(* The arithmetic functions below are WasmCert's. Keep their results
   and failures explicit so that calls and control consume the right stack. *)
Definition one v := Some [BI_const v].
Definition computed x := option_bind one x.
Inductive numeric : list basic_instruction -> option (list basic_instruction) -> Prop :=
| unary t op v :
    types_agree t v = true ->
    numeric [BI_const v; BI_unop t op] (one (app_unop op v))
| binary t op a b :
    types_agree t a = true -> types_agree t b = true ->
    numeric [BI_const a; BI_const b; BI_binop t op] (computed (app_binop op a b))
| test32 op x :
    numeric [BI_const (VAL_int32 x); BI_testop T_i32 op]
      (one (VAL_int32 (wasm_bool (@app_testop_i i32t op x))))
| test64 op x :
    numeric [BI_const (VAL_int64 x); BI_testop T_i64 op]
      (one (VAL_int32 (wasm_bool (@app_testop_i i64t op x))))
| compare_values t op a b :
    types_agree t a = true -> types_agree t b = true ->
    numeric [BI_const a; BI_const b; BI_relop t op]
      (one (VAL_int32 (wasm_bool (app_relop op a b))))
| convert a b sign v :
    types_agree a v = true -> Truncation.compatible b sign v ->
    numeric [BI_const v; BI_cvtop b CVO_convert a sign] (computed (cvt b sign v))
| reinterpret a b v :
    types_agree a v = true ->
    numeric [BI_const v; BI_cvtop b CVO_reinterpret a None] (one (wasm_deserialise (bits v) b)).

Lemma numeric_step code out :
  numeric code out ->
  reduce_simple (to_e_list code) (match out with Some xs => to_e_list xs | None => [AI_trap] end).
Proof.
  intros op. destruct op.
  - apply rs_unop.
  - destruct (app_binop op a b) eqn:ok; [now apply rs_binop_success|now apply rs_binop_failure].
  - apply rs_testop_i32.
  - apply rs_testop_i64.
  - apply rs_relop.
  - destruct (cvt b sign v) eqn:ok; [now apply rs_convert_success|now apply rs_convert_failure].
  - now apply rs_reinterpret.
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
| pure code out :
    numeric code out ->
    operation decls f st code (option_map (fun values => (st,values)) out)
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
  agrees bases st s -> operation (declarations (layout s)) f st code out ->
  match out with
  | Some (next,values) => exists after, agrees bases next after /\ layout after = layout s /\
      reduce (host_instance:=host_instance) tt s f (to_e_list code) tt after f (to_e_list values)
  | None => reduce (host_instance:=host_instance) tt s f (to_e_list code) tt s f [AI_trap]
  end.
Proof.
  intros same step. destruct step as
    [i size pages k op t packed align off row index image start x result unchanged|
     i size pages k v t packed align off typed index image start n updated|
     code out pure_step|j k m t x index decl raw|j k v index decl|
     j v arg|v| |].
  - pose proof (execute_load _ _ _ f _ _ _ k _ _ _ align off same row index image) as load.
    cbn zeta in load. fold start in load. fold x in load.
    destruct (Nat.leb _ _) eqn:ok; [|exact load].
    exists s. split; [exact same|]. split; [reflexivity|]. rewrite unchanged by now apply Nat.leb_le. exact (proj1 load).
  - pose proof (execute_store _ _ _ f _ _ _ k v t packed align off same typed index image) as store.
    cbn zeta in store. fold start n in store.
    destruct (Nat.leb _ _) eqn:ok; [|exact store].
    destruct store as [ms [limits_ok [step post]]]. exists (upd_s_mem s ms).
    split; [exact post|]. split; [|exact step].
    unfold layout. cbn [upd_s_mem s_funcs s_globals s_tables s_mems].
    now rewrite limits_ok.
  - apply numeric_step in pure_step. destruct out as [values|].
    + exists s. split; [exact same|]. split; [reflexivity|]. now apply r_simple.
    + now apply r_simple.
  - exists s. split; [exact same|]. split; [reflexivity|].
    rewrite (proj1 same) in raw. unfold GlobalValues.words in raw.
    unfold layout in decl. cbn [declarations] in decl.
    rewrite nth_error_map in decl, raw.
    destruct (nth_error (s_globals s) k) as [g|] eqn:hit; [|discriminate].
    cbn [option_map declaration] in decl, raw. injection decl as <- <-. injection raw as <-.
    rewrite decode_global. apply r_get_global. unfold sglob_val, sglob, sglob_ind. rewrite index. cbn [option_bind]. now rewrite hit.
  - unfold layout in decl. cbn [declarations] in decl.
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
  pose proof (pure decls f st _ _
    (binary t (Binop_i BOI_add) _ _ (typed x) (typed y))) as add.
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
