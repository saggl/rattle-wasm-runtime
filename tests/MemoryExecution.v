(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith ZArith Relations.Relation_Operators.
From Wasm Require Import datatypes operations opsem interpreter_func.
From Proof Require Import FunctionBridge SegmentPlacement Instantiation GlobalValues
  StoreViews LinkedStores MemoryWrites MemoryLoads.
Import ListNotations interpreter_func.EmptyHost.

(* On a trap the current store is retained. A successful instruction
   replaces just its operands and opcode, keeping the rest of the stack. *)
Definition outcome := option (state * list basic_instruction).

Inductive operation (inst : instance) (st : state) : list basic_instruction -> outcome -> Prop :=
| read_memory i size pages k op t packed align off :
    access_at op (BI_load t packed) ->
    nth_error (inst_memory inst) 0 = Some i ->
    nth_error (memories st) i = Some (size,pages) ->
    let start := effective k off in
    let x := raw_word pages start (width op) in
    let result := extend (width op) (result_bits op) (signed_load op) x in
    (* Only continue with the reference result when extension preserves it. *)
    (start + width op <= size -> result = x) ->
    operation inst st [BI_const (VAL_int32 k); BI_load t packed align off]
      (if Nat.leb (start + width op) size
       then Some (st,[BI_const (of_word t result)]) else None)
| write_memory i size pages k v t packed align off :
    types_agree t v = true ->
    nth_error (inst_memory inst) 0 = Some i ->
    nth_error (memories st) i = Some (size,pages) ->
    let start := effective k off in
    let n := access_width t packed in
    let updated := StoreViews.write_bytes pages start (map octet (payload n v)) in
    operation inst st [BI_const (VAL_int32 k); BI_const v; BI_store t packed align off]
      (if Nat.leb (start + n) size then
        Some (State (globals st) (StoreViews.set (memories st) i (size,updated))
          (histories st),[]) else None)
| calculate t op a b :
    is_int_t t = true -> types_agree t a = true -> types_agree t b = true ->
    operation inst st [BI_const a; BI_const b; BI_binop t (Binop_i op)]
      (option_map (fun v => (st,[BI_const v])) (app_binop (Binop_i op) a b)).

Lemma operation_step bases st s inst locals code out :
  agrees bases st s -> operation inst st code out ->
  let f := Build_frame locals inst in
  match out with
  | Some (next,values) => exists after, agrees bases next after /\
      reduce (host_instance:=host_instance) tt s f (to_e_list code) tt after f (to_e_list values)
  | None => reduce (host_instance:=host_instance) tt s f (to_e_list code) tt s f [AI_trap]
  end.
Proof.
  intros same step f. destruct step as
    [i size pages k op t packed align off row index image start x result unchanged|
     i size pages k v t packed align off typed index image start n updated|
     t op a b integer left right].
  - pose proof (execute_load _ _ _ f _ _ _ k _ _ _ align off same row index image) as load.
    cbn zeta in load. fold start in load. fold x in load.
    destruct (Nat.leb _ _) eqn:ok; [|exact load].
    exists s. split; [exact same|]. rewrite unchanged by now apply Nat.leb_le. exact (proj1 load).
  - pose proof (execute_store _ _ _ f _ _ _ k v t packed align off same typed index image) as store.
    cbn zeta in store. fold start n in store.
    destruct (Nat.leb _ _) eqn:ok; [|exact store].
    destruct store as [after [step post]]. exists after. auto.
  - destruct (app_binop (Binop_i op) a b) as [v|] eqn:computed.
    + exists s. split; [exact same|]. apply r_simple. now apply rs_binop_success.
    + apply r_simple. now apply rs_binop_failure.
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

Inductive memory_body (inst : instance) :
    state -> list basic_instruction -> state -> stop -> Prop :=
| ended st code how :
    simple_body code = Some how -> memory_body inst st code st how
| continued st stack code rest next values final how :
    operation inst st code (Some (next,values)) ->
    memory_body inst next (surround stack values rest) final how ->
    memory_body inst st (surround stack code rest) final how
| failed st stack code rest :
    operation inst st code None ->
    memory_body inst st (surround stack code rest) st Trapped.

Lemma memory_steps bases inst st code final how locals caller :
  memory_body inst st code final how ->
  forall s, agrees bases st s ->
    exists after, agrees bases final after /\
      reduce_trans (host_instance:=host_instance)
        (running s caller (Build_frame locals inst) code)
        (tt,after,caller,terminal_code how).
Proof.
  intros steps. induction steps as [st code how end_ok|
    st stack code rest next values final how op _ ih|
    st stack code rest op]; intros s same.
  - exists s. split; [exact same|now apply simple_steps].
  - destruct (operation_step _ _ _ _ locals _ _ same op) as [mid [agree step]].
    destruct (ih mid agree) as [after [post finish]].
    exists after. split; [exact post|]. eapply rt_trans; [|exact finish].
    apply rt_step. unfold reduce_tuple, running. apply r_local.
    eapply r_label with (lh:=LH_rec [] 0 [] (LH_base stack (to_e_list rest)) []);
      [exact step|now rewrite <- surround_code|now rewrite <- surround_code].
  - exists s. split; [exact same|].
    eapply rt_trans; [|apply propagate_trap with (callee:=Build_frame locals inst)
      (stack:=stack) (rest:=rest)].
    apply rt_step. unfold reduce_tuple, running. apply r_local.
    eapply r_label with (lh:=LH_rec [] 0 [] (LH_base stack (to_e_list rest)) []);
      [exact (operation_step _ _ _ _ locals _ _ same op)|now rewrite <- surround_code|reflexivity].
Qed.

(* In particular, adding any two words wraps at the destination width.
   The natural-number sum can be formed before either operand is masked. *)
Lemma addition inst st t x y :
  is_int_t t = true ->
  operation inst st [BI_const (of_word t x); BI_const (of_word t y); BI_binop t (Binop_i BOI_add)]
    (Some (st,[BI_const (of_word t (x+y))])).
Proof.
  intros integer.
  assert (forall z, types_agree t (of_word t z) = true) as typed by (destruct t; reflexivity).
  pose proof (calculate inst st t BOI_add _ _ integer (typed x) (typed y)) as add.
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

(* A destination can alias the source. Read the original bytes, add
   at the chosen integer width, then serialize only the requested bytes. *)
Theorem load_add_store inst st i size pages src dst t op read_pack write_pack
    read_align write_align read_off write_off amount rest final how :
  access_at op (BI_load t read_pack) -> signed_load op = false ->
  is_int_t t = true ->
  nth_error (inst_memory inst) 0 = Some i ->
  nth_error (memories st) i = Some (size,pages) ->
  let source := effective src read_off in
  let destination := effective dst write_off in
  let n := access_width t write_pack in
  source + width op <= size -> destination + n <= size ->
  let x := raw_word pages source (width op) in
  let sum := of_word t (x + amount) in
  let written := StoreViews.write_bytes pages destination (map octet (payload n sum)) in
  memory_body inst (State (globals st) (StoreViews.set (memories st) i (size,written))
    (histories st)) rest final how ->
  memory_body inst st
    (BI_const (VAL_int32 dst) :: BI_const (VAL_int32 src) :: BI_load t read_pack read_align read_off ::
     BI_const (of_word t amount) :: BI_binop t (Binop_i BOI_add) ::
     BI_store t write_pack write_align write_off :: rest) final how.
Proof.
  intros row unsigned integer index image source destination n inside fits x sum written finish.
  pose proof (read_memory inst st i size pages src op t read_pack read_align read_off
    row index image) as load.
  cbn zeta in load. fold source x in load. rewrite unsigned in load.
  specialize (load (fun _ => eq_refl)). rewrite (proj2 (Nat.leb_le _ _) inside) in load.
  pose proof (addition inst st t x amount integer) as add.
  assert (types_agree t sum = true) as typed by (unfold sum; destruct t; reflexivity).
  pose proof (write_memory inst st i size pages dst sum t write_pack write_align write_off
    typed index image) as store.
  cbn zeta in store. fold destination n in store. rewrite (proj2 (Nat.leb_le _ _) fits) in store.
  set (write := BI_store t write_pack write_align write_off).
  eapply continued with (stack:=[VAL_int32 dst])
    (rest:=BI_const (of_word t amount) :: BI_binop t (Binop_i BOI_add) :: write :: rest)
    (code:=[BI_const (VAL_int32 src); BI_load t read_pack read_align read_off]); [exact load|].
  eapply continued with (stack:=[VAL_int32 dst]) (rest:=write :: rest)
    (code:=[BI_const (of_word t x); BI_const (of_word t amount); BI_binop t (Binop_i BOI_add)]);
    [exact add|].
  eapply continued with (stack:=[]) (rest:=rest)
    (code:=[BI_const (VAL_int32 dst); BI_const sum; write]); [exact store|exact finish].
Qed.

Print Assumptions load_add_store.
