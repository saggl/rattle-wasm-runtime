(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Relations.Relation_Operators.
From Wasm Require Import datatypes operations opsem interpreter_func.
From Proof Require Import Instantiation GlobalValues StoreViews LinkedStores.
Import ListNotations interpreter_func.EmptyHost.

(* A write uses the defining instance, which may differ from the module
   that requested the start. Check mutability and type at every step. *)
Definition assign (s : store_record) k (v : datatypes.value) :=
  Build_store_record (s_funcs s) (s_tables s) (s_mems s)
    (StoreViews.set (s_globals s) k (Build_global MUT_mut v)).

Definition written st k v :=
  State (StoreViews.set (globals st) k (word v)) (memories st) (histories st).

Lemma assign_agrees bases st s k v :
  agrees bases st s -> agrees bases (written st k v) (assign s k v).
Proof.
  intros [same resources]. split; [|exact resources].
  cbn [written globals]. rewrite same. unfold words. cbn [assign s_globals].
  generalize (s_globals s). clear. intros gs. revert k.
  induction gs; intros [|k]; cbn [map StoreViews.set]; try reflexivity.
  now rewrite IHgs.
Qed.

Lemma assign_update s inst i k old v :
  nth_error (inst_globs inst) i = Some k ->
  nth_error (s_globals s) k = Some (Build_global MUT_mut old) ->
  supdate_glob s inst i v = Some (assign s k v).
Proof.
  intros slot hit. unfold supdate_glob, sglob_ind. rewrite slot.
  cbn [option_bind]. unfold supdate_glob_s. rewrite hit.
  unfold assign. cbn [option_map g_mut].
  enough (seq.set_nth (Build_global MUT_mut v) (s_globals s) k (Build_global MUT_mut v) =
          StoreViews.set (s_globals s) k (Build_global MUT_mut v)) as eq by now rewrite eq.
  clear slot. revert k hit. induction (s_globals s); intros [|k] hit; try discriminate;
    cbn [seq.set_nth StoreViews.set]; [reflexivity|]. f_equal. now apply IHl.
Qed.

(* Record only the ordered slot and bit updates for the model. The
   terminal instruction can discard a suffix containing further writes. *)
Inductive writes (inst : instance) :
    store_record -> list basic_instruction -> list (nat * datatypes.value) ->
    store_record -> stop -> Prop :=
| end_writes s code how :
    simple_body code = Some how -> writes inst s code [] s how
| skip_nop s code changes final how :
    writes inst s code changes final how ->
    writes inst s (BI_nop :: code) changes final how
| write_global s code changes final how i k old v :
    nth_error (inst_globs inst) i = Some k ->
    nth_error (s_globals s) k = Some (Build_global MUT_mut old) ->
    types_agree (typeof old) v = true ->
    writes inst (assign s k v) code changes final how ->
    writes inst s (BI_const v :: BI_set_global i :: code) ((k,v) :: changes) final how.

Definition commit_globals st (changes : list (nat * datatypes.value)) :=
  fold_left (fun current change => written current (fst change) (snd change)) changes st.

Lemma write_steps inst s code changes final how locals caller :
  writes inst s code changes final how ->
  reduce_trans (host_instance:=host_instance)
    (running s caller (Build_frame locals inst) code) (tt,final,caller,terminal_code how).
Proof.
  intros steps. induction steps as [s code how end_ok|s code changes final how _ ih|
    s code changes final how i k old v slot hit typed _ ih].
  - now apply simple_steps.
  - eapply rt_trans; [|exact ih]. apply rt_step. unfold reduce_tuple, running, active_body. apply r_local.
    eapply r_label with (lh:=LH_rec [] 0 [] (LH_base [] (to_e_list code)) [])
      (es:=[AI_basic BI_nop]) (es':=[]); [apply r_simple; apply rs_nop|reflexivity|reflexivity].
  - eapply rt_trans; [|exact ih]. apply rt_step. unfold reduce_tuple, running, active_body. apply r_local.
    eapply r_label with (lh:=LH_rec [] 0 [] (LH_base [] (to_e_list code)) [])
      (es:=[AI_basic (BI_const v); AI_basic (BI_set_global i)]) (es':=[]).
    + apply r_set_global. eapply assign_update; eassumption.
    + reflexivity.
    + reflexivity.
Qed.

Definition start_writes (s : store_record) addr changes final how :=
  exists inst ts code,
    nth_error (s_funcs s) addr = Some (FC_func_native inst (Tf [] []) ts code) /\
    writes inst s code changes final how.

Lemma write_invocation (s : store_record) addr changes final how f :
  start_writes s addr changes final how ->
  reduce_trans (host_instance:=host_instance)
    (tt,s,f,[AI_invoke addr]) (tt,final,f,terminal_code how).
Proof.
  intros [inst [ts [code [closure steps]]]].
  eapply rt_trans; [eapply enter_native; exact closure|].
  eapply write_steps. exact steps.
Qed.

Theorem write_effects bases st s addr changes final how :
  agrees bases st s -> start_writes s addr changes final how ->
  agrees bases (commit_globals st changes) final.
Proof.
  intros same [inst [ts [code [_ steps]]]].
  revert st same. induction steps; intros st same; try assumption.
  - now apply IHsteps.
  - apply IHsteps. now apply assign_agrees.
Qed.
