(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia Relations.Relation_Operators.
From Wasm Require Import datatypes operations opsem interpreter_func.
From Proof Require Import Instantiation SegmentPlacement SharedStore MemoryExecution.
Import ListNotations interpreter_func.EmptyHost.

Definition set_local f i v :=
  Build_frame (seq.set_nth v (f_locs f) i v) (f_inst f).

Lemma local_slots f i old v :
  nth_error (f_locs f) i = Some old -> typeof v = typeof old ->
  let next := set_local f i v in
  f_inst next = f_inst f /\
  map typeof (f_locs next) = map typeof (f_locs f) /\
  nth_error (f_locs next) i = Some v /\
  forall j w, i <> j -> nth_error (f_locs f) j = Some w ->
    nth_error (f_locs next) j = Some w.
Proof.
  intros hit typed. cbn [set_local f_inst f_locs]. split; [reflexivity|].
  split.
  - revert i hit. induction (f_locs f) as [|x xs ih]; intros [|i] hit; try discriminate.
    + injection hit as ->. cbn [map seq.set_nth]. now rewrite typed.
    + cbn [map seq.set_nth]. f_equal. apply ih. exact hit.
  - split; [apply at_update|]. intros. now apply other_slot_existing.
Qed.

(* Each label suspends its outer operands and following instructions.
   A branch to a loop restarts its instruction with no operands in Core 1.0.
   Finishing the loop normally still produces its declared results. *)
Record label := Label {
  pending : list datatypes.value;
  outputs : list value_type;
  repeat_body : option (list basic_instruction);
  suffix : list basic_instruction
}.

Definition arity l := match repeat_body l with Some _ => 0 | None => length (outputs l) end.
Definition continuation l := match repeat_body l with
  | Some body => [BI_loop (Tf [] (outputs l)) body]
  | None => []
  end.
Definition around l es :=
  lfill (LH_base (pending l) (to_e_list (suffix l)))
    [AI_label (arity l) (to_e_list (continuation l)) es].
Fixpoint wrap labels es :=
  match labels with
  | [] => es
  | l :: outer => wrap outer (around l es)
  end.

Definition body_at (s : store_record) (caller : frame) f n labels code :=
  (tt,s,caller,[AI_local n f [AI_label n [] (wrap labels (to_e_list code))]]).

Lemma lift_label (s s' : store_record) f f' es es' labels :
  reduce (host_instance:=host_instance) tt s f es tt s' f' es' ->
  reduce (host_instance:=host_instance) tt s f (wrap labels es) tt s' f' (wrap labels es').
Proof.
  intros step. revert es es' step. induction labels as [|l outer ih]; [auto|].
  intros es es' step. apply ih.
  eapply r_label with (lh:=LH_rec (pending l) (arity l) (to_e_list (continuation l))
    (LH_base [] []) (to_e_list (suffix l))); [exact step| |];
    unfold around; cbn [lfill]; rewrite !seq.cats0; reflexivity.
Qed.

Lemma lift_frame (s s' : store_record) f f' caller n labels es es' :
  reduce (host_instance:=host_instance) tt s f es tt s' f' es' ->
  reduce (host_instance:=host_instance)
    tt s caller [AI_local n f [AI_label n [] (wrap labels es)]]
    tt s' caller [AI_local n f' [AI_label n [] (wrap labels es')]].
Proof.
  intro step. apply r_local.
  eapply r_label with (lh:=LH_rec [] n [] (LH_base [] []) [])
    (es:=wrap labels es) (es':=wrap labels es');
    [now apply lift_label| |]; cbn [lfill]; rewrite !seq.cats0; reflexivity.
Qed.

Lemma single_step (s s' : store_record) f f' caller n labels stack rest code values :
  reduce (host_instance:=host_instance) tt s f (to_e_list code) tt s' f' (to_e_list values) ->
  reduce_trans (host_instance:=host_instance)
    (body_at s caller f n labels (surround stack code rest))
    (body_at s' caller f' n labels (surround stack values rest)).
Proof.
  intros step. unfold body_at. rewrite <- !surround_code. apply rt_step. unfold reduce_tuple.
  apply lift_frame. eapply r_label with (lh:=LH_base stack (to_e_list rest)); [exact step| |]; reflexivity.
Qed.

Lemma const_values vs : const_list (v_to_e_list vs) = true.
Proof. induction vs; [reflexivity|exact IHvs]. Qed.

Lemma constants vs : to_e_list (map BI_const vs) = v_to_e_list vs.
Proof. induction vs; [reflexivity|exact (f_equal (cons (v_to_e a)) IHvs)]. Qed.

Definition condition c := if Wasm_int.Int32.eq_dec c (Wasm_int.int_zero i32m) then false else true.

Inductive control : frame -> list label -> list basic_instruction ->
    frame -> list label -> list basic_instruction -> Prop :=
| write_local f ls stack rest j old v :
    nth_error (f_locs f) j = Some old -> typeof v = typeof old ->
    control f ls (surround stack [BI_const v; BI_set_local j] rest)
      (set_local f j v) ls (surround stack [] rest)
| tee_local f ls stack rest j v :
    control f ls (surround stack [BI_const v; BI_tee_local j] rest)
      f ls (surround stack [BI_const v; BI_const v; BI_set_local j] rest)
| choose f ls stack rest x y c :
    typeof x = typeof y ->
    control f ls (surround stack [BI_const x; BI_const y; BI_const (VAL_int32 c); BI_select] rest)
      f ls (surround stack [BI_const (if condition c then x else y)] rest)
| enter_block f ls stack rest ts code :
    control f ls (surround stack [BI_block (Tf [] ts) code] rest)
      f (Label stack ts None rest :: ls) code
| enter_loop f ls stack rest ts code :
    control f ls (surround stack [BI_loop (Tf [] ts) code] rest)
      f (Label stack ts (Some code) rest :: ls) code
| decide f ls stack rest c ts yes no :
    control f ls (surround stack [BI_const (VAL_int32 c); BI_if (Tf [] ts) yes no] rest)
      f ls (surround stack [BI_block (Tf [] ts) (if condition c then yes else no)] rest)
| leave f ls l vs :
    map typeof vs = outputs l ->
    control f (l :: ls) (map BI_const vs)
      f ls (surround (pending l) (map BI_const vs) (suffix l))
| conditional_branch f ls stack rest i c :
    control f ls (surround stack [BI_const (VAL_int32 c); BI_br_if i] rest)
      f ls (surround stack (if condition c then [BI_br i] else []) rest)
| table_branch f ls stack rest choices default c :
    control f ls (surround stack [BI_const (VAL_int32 c); BI_br_table choices default] rest)
      f ls (surround stack [BI_br (nth (Wasm_int.nat_of_uint i32m c) choices default)] rest).

Lemma control_step s caller n f ls code f' ls' code' :
  control f ls code f' ls' code' ->
  reduce_trans (host_instance:=host_instance)
    (body_at s caller f n ls code) (body_at s caller f' n ls' code').
Proof.
  intros step. destruct step.
  - apply single_step. eapply r_set_local with (vd:=v); [reflexivity| |reflexivity].
    apply (ssrbool.introT ssrnat.ltP). apply nth_error_Some. now rewrite H.
  - apply single_step, r_simple. apply rs_tee_local. reflexivity.
  - apply single_step, r_simple. unfold condition. destruct Wasm_int.Int32.eq_dec;
      [now apply rs_select_false|now apply rs_select_true].
  - apply rt_step. unfold reduce_tuple, body_at. rewrite <- surround_code.
    cbn [wrap]. apply lift_frame. eapply r_label with (lh:=LH_base stack (to_e_list rest))
      (es:=[AI_basic (BI_block (Tf [] ts) code)]) (es':=[AI_label (length ts) [] (to_e_list code)]);
      [apply r_simple; eapply rs_block with (vs:=[]) (n:=0)| |]; reflexivity.
  - apply rt_step. unfold reduce_tuple, body_at. rewrite <- surround_code.
    cbn [wrap]. apply lift_frame. set (loop := AI_basic (BI_loop (Tf [] ts) code)).
    eapply r_label with (lh:=LH_base stack (to_e_list rest)) (es:=[loop])
      (es':=[AI_label 0 [loop] (to_e_list code)]);
      [apply r_simple; eapply rs_loop with (vs:=[]) (m:=length ts)| |]; reflexivity.
  - apply single_step, r_simple. unfold condition. destruct Wasm_int.Int32.eq_dec;
      [now apply rs_if_false|now apply rs_if_true].
  - apply rt_step. unfold reduce_tuple, body_at. rewrite <- surround_code, !constants.
    cbn [wrap]. apply lift_frame. eapply r_label with (lh:=LH_base (pending l) (to_e_list (suffix l)))
      (es:=[AI_label (arity l) (to_e_list (continuation l)) (v_to_e_list vs)])
      (es':=v_to_e_list vs); [apply r_simple, rs_label_const, const_values| |]; reflexivity.
  - apply single_step, r_simple. unfold condition. destruct Wasm_int.Int32.eq_dec;
      [now apply rs_br_if_false|now apply rs_br_if_true].
  - apply single_step, r_simple.
    destruct (lt_dec (Wasm_int.nat_of_uint i32m c) (length choices)).
    + apply rs_br_table; [now apply (ssrbool.introT ssrnat.ltP)|now apply nth_error_nth'].
    + rewrite nth_overflow by lia. apply rs_br_table_length. apply (ssrbool.introT ssrnat.leP). lia.
Qed.

Lemma wrap_app inner outer es :
  wrap (inner ++ outer) es = wrap outer (wrap inner es).
Proof. revert es. induction inner; [reflexivity|intros; apply IHinner]. Qed.

(* WasmCert counts the labels inside the target, starting at zero. *)
Lemma nested_context ls stack rest :
  exists hole : lholed (length ls), forall es,
    lfill hole es = wrap ls (lfill (LH_base stack (to_e_list rest)) es).
Proof.
  induction ls using rev_ind.
  - exists (LH_base stack (to_e_list rest)). reflexivity.
  - destruct IHls as [hole inside]. rewrite app_length, Nat.add_1_r.
    exists (LH_rec (pending x) (arity x) (to_e_list (continuation x)) hole
      (to_e_list (suffix x))). intros es. rewrite wrap_app. cbn [lfill].
    rewrite inside. reflexivity.
Qed.

Definition branch_code stack vs depth rest :=
  surround stack (map BI_const vs ++ [BI_br depth]) rest.

Lemma branch_reduction s caller f n inner l outer stack vs rest :
  length vs = arity l ->
  reduce_tuple (host_instance:=host_instance)
    (body_at s caller f n (inner ++ l :: outer) (branch_code stack vs (length inner) rest))
    (body_at s caller f n outer
      (surround (pending l) (map BI_const vs ++ continuation l) (suffix l))).
Proof.
  intros count. destruct (nested_context inner stack rest) as [hole nested].
  unfold reduce_tuple, body_at, branch_code.
  rewrite wrap_app, <- !surround_code. cbn [wrap]. apply lift_frame.
  unfold around. eapply r_label with (lh:=LH_base (pending l) (to_e_list (suffix l)));
    [apply r_simple|reflexivity|reflexivity].
  change (map BI_const vs ++ continuation l) with (surround vs [] (continuation l)).
  rewrite <- surround_code.
  eapply rs_br with (lh:=hole) (vs:=v_to_e_list vs).
  - apply const_values.
  - unfold v_to_e_list. now rewrite map_length.
  - change (map BI_const vs ++ [BI_br (length inner)]) with (surround vs [BI_br (length inner)] []).
    rewrite <- surround_code, nested. reflexivity.
Qed.

Lemma branch_step s caller f n inner l outer stack vs rest :
  length vs = arity l ->
  reduce_trans (host_instance:=host_instance)
    (body_at s caller f n (inner ++ l :: outer) (branch_code stack vs (length inner) rest))
    (body_at s caller f n outer
      (surround (pending l) (map BI_const vs ++ continuation l) (suffix l))).
Proof. intros count. apply rt_step. now apply branch_reduction. Qed.

Lemma branch_exit (s : store_record) caller f ls stack vs rest :
  reduce_trans (host_instance:=host_instance)
    (body_at s caller f (length vs) ls (branch_code stack vs (length ls) rest))
    (tt,s,caller,v_to_e_list vs).
Proof.
  destruct (nested_context ls stack rest) as [hole nested].
  eapply rt_trans with (y:=(tt,s,caller,[AI_local (length vs) f (v_to_e_list vs)])).
  - apply rt_step. unfold reduce_tuple, body_at, branch_code. rewrite <- surround_code.
    apply r_local, r_simple. rewrite <- (seq.cats0 (v_to_e_list vs)) at 1.
    eapply rs_br with (lh:=hole) (vs:=v_to_e_list vs).
    + apply const_values.
    + unfold v_to_e_list. apply map_length.
    + change (map BI_const vs ++ [BI_br (length ls)]) with (surround vs [BI_br (length ls)] []).
      rewrite <- surround_code, nested. reflexivity.
  - apply rt_step. unfold reduce_tuple. apply r_simple, rs_local_const.
    + apply const_values.
    + unfold v_to_e_list. apply map_length.
Qed.

Lemma explicit_return (s : store_record) caller f ls stack vs rest :
  reduce_trans (host_instance:=host_instance)
    (body_at s caller f (length vs) ls (surround stack (map BI_const vs ++ [BI_return]) rest))
    (tt,s,caller,v_to_e_list vs).
Proof.
  destruct (nested_context ls stack rest) as [hole nested].
  unfold body_at. rewrite <- surround_code. apply rt_step. unfold reduce_tuple. apply r_simple.
  eapply rs_return with (lh:=LH_rec [] (length vs) [] hole []).
  - apply const_values.
  - unfold v_to_e_list. apply map_length.
  - change (map BI_const vs ++ [BI_return]) with (surround vs [BI_return] []).
    rewrite <- surround_code. cbn [lfill]. rewrite nested. reflexivity.
Qed.

Lemma unwind (s : store_record) caller f n ls stack rest :
  reduce_trans (host_instance:=host_instance)
    (tt,s,caller,[AI_local n f [AI_label n []
      (wrap ls (lfill (LH_base stack (to_e_list rest)) [AI_trap]))]])
    (tt,s,caller,[AI_trap]).
Proof.
  revert stack rest. induction ls as [|l outer ih]; intros stack rest.
  - apply propagate_trap.
  - set (es := lfill (LH_base stack (to_e_list rest)) [AI_trap]).
    assert (reduce_trans (host_instance:=host_instance)
      (tt,s,caller,[AI_local n f [AI_label n [] (wrap outer (around l es))]])
      (tt,s,caller,[AI_local n f [AI_label n [] (wrap outer (around l [AI_trap]))]])) as discard.
    { assert (es = [AI_trap] \/ es <> [AI_trap]) as [->|more].
      { unfold es. destruct stack,rest; [now left|right..]; discriminate. }
      - apply rt_refl.
      - apply rt_step. unfold reduce_tuple. apply lift_frame.
        unfold around. eapply r_label with
          (lh:=LH_rec (pending l) (arity l) (to_e_list (continuation l))
            (LH_base [] []) (to_e_list (suffix l))) (es:=es) (es':=[AI_trap]).
        + apply r_simple. eapply rs_trap with (lh:=LH_base stack (to_e_list rest)); [exact more|reflexivity].
        + cbn [lfill]. rewrite !seq.cats0. reflexivity.
        + reflexivity. }
    eapply rt_trans; [exact discard|]. eapply rt_trans; [|exact (ih (pending l) (suffix l))].
    apply rt_step. unfold reduce_tuple. apply lift_frame.
    eapply r_label with (lh:=LH_base (pending l) (to_e_list (suffix l)))
      (es:=[AI_label (arity l) (to_e_list (continuation l)) [AI_trap]]) (es':=[AI_trap]);
      [apply r_simple, rs_label_trap|reflexivity|reflexivity].
Qed.
