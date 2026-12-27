(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia.
From Wasm Require Import datatypes operations opsem interpreter_func.
From Proof Require Import GlobalValues StoreViews LinkedStores MemoryExecution.
Import ListNotations interpreter_func.EmptyHost.

Definition element (env : environment) f c :=
  let index := Wasm_int.nat_of_uint i32m c in
  match inst_tab (f_inst f) with
  | [] => None
  | i :: _ => nth index (nth i (slots_of env) []) None
  end.

Lemma element_lookup s f c :
  element (layout s) f c = stab_addr s f (Wasm_int.nat_of_uint i32m c).
Proof.
  unfold element, stab_addr, stab_index. destruct (inst_tab (f_inst f)) as [|i rest]; [reflexivity|].
  cbn [layout slots_of].
  destruct (nth_error (s_tables s) i) as [tab|] eqn:hit.
  - assert (nth i (GlobalValues.tables s) [] = table_data tab) as slots.
    { apply nth_error_nth. unfold GlobalValues.tables. now rewrite nth_error_map, hit. }
    etransitivity; [exact (f_equal (fun xs => nth (Wasm_int.nat_of_uint i32m c) xs None) slots)|]. cbn [option_bind].
    destruct (nth_error (table_data tab) (Wasm_int.nat_of_uint i32m c)) eqn:at_c.
    + exact (nth_error_nth _ _ None at_c).
    + apply nth_overflow. now apply nth_error_None.
  - apply nth_error_None in hit.
    assert (nth i (GlobalValues.tables s) [] = []) as empty.
    { apply nth_overflow. unfold GlobalValues.tables. now rewrite map_length. }
    etransitivity; [exact (f_equal (fun xs => nth (Wasm_int.nat_of_uint i32m c) xs None) empty)|].
    now destruct (Wasm_int.nat_of_uint i32m c).
Qed.

(* If a linked state is represented by sparse element segments, resolving
   the same slot yields the projected address of the defining instance. *)
Lemma history_lookup bases st s f c i owner size entries :
  agrees bases st s ->
  nth_error (inst_tab (f_inst f)) 0 = Some i ->
  nth_error (histories st) i = Some (owner,size,entries) ->
  let k := Wasm_int.nat_of_uint i32m c in
  if Nat.ltb k size then
    target bases (table_lookup entries owner k None) (element (layout s) f c)
  else element (layout s) f c = None.
Proof.
  intros [_ [_ tables]] index hit k. unfold element. fold k.
  destruct (inst_tab (f_inst f)) as [|j rest]; [discriminate|]. injection index as ->.
  change ((if Nat.ltb k size then
    target bases (table_lookup entries owner k None) (nth k (nth i (GlobalValues.tables s) []) None)
    else nth k (nth i (GlobalValues.tables s) []) None = None)).
  revert i hit. induction tables as [|t slots ts more pair tail ih]; intros [|i] hit; try discriminate.
  - injection hit as ->. destruct pair as [len same].
    change (size = length slots) in len. cbn [nth].
    destruct (Nat.ltb k size) eqn:ok.
    + apply same. now apply Nat.ltb_lt in ok; rewrite <- len.
    + apply nth_overflow. apply Nat.ltb_ge in ok. rewrite len in ok. exact ok.
  - now apply ih.
Qed.

Definition call_instruction (selector : option Wasm_int.Int32.int) j :=
  match selector with
  | None => [BI_call j]
  | Some c => [BI_const (VAL_int32 c); BI_call_indirect j]
  end.

Definition resolves env f selector j a (closure : function_closure) :=
  match selector with
  | None => nth_error (inst_funcs (f_inst f)) j = Some a
  | Some c => element env f c = Some a /\
      nth_error (inst_types (f_inst f)) j = Some (cl_type closure)
  end.

Lemma dispatch s f selector j a closure :
  resolves (layout s) f selector j a closure ->
  nth_error (s_funcs s) a = Some closure ->
  reduce (host_instance:=host_instance)
    tt s f (to_e_list (call_instruction selector j)) tt s f [AI_invoke a].
Proof.
  destruct selector as [c|]; cbn [resolves call_instruction].
  - intros [slot typed] found. rewrite element_lookup in slot.
    eapply r_call_indirect_success; eassumption.
  - intros index _. apply r_call. exact index.
Qed.

Inductive rejected (env : environment) f c j : Prop :=
| no_element : element env f c = None -> rejected env f c j
| wrong_type a closure :
    element env f c = Some a ->
    nth_error (functions_of env) a = Some closure ->
    nth_error (inst_types (f_inst f)) j <> Some (cl_type closure) ->
    rejected env f c j.

Lemma rejected_step s f c j :
  rejected (layout s) f c j ->
  reduce (host_instance:=host_instance)
    tt s f (to_e_list (call_instruction (Some c) j)) tt s f [AI_trap].
Proof.
  intros bad. destruct bad as [slot|a closure slot found mismatch]; rewrite element_lookup in slot.
  - now apply r_call_indirect_failure2.
  - eapply r_call_indirect_failure1; [exact slot|exact found|exact mismatch].
Qed.
