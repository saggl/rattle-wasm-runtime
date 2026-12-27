(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia Relations.Relation_Operators.
From Wasm Require Import datatypes operations opsem interpreter_func.
From Proof Require Import HostExecution MeteredCalls EntryExecution CallExecution.
From Proof Require Reference StateAccess StoreEffects MemoryExecution FunctionExecution FrameExecution.
Import ListNotations interpreter_func.EmptyHost.
Local Notation word := GlobalValues.word.
Local Notation layout := MemoryExecution.layout.
Local Notation final := StoreEffects.final_store.
Local Opaque Nat.pow.

Section Calls.
Variable all : list instance.
Variable program : CallExecution.program.
Variable core : bool.

(* An invocation can change global values and memory contents and sizes.
   The address spaces, global types, memory limits and closures are fixed. *)
Definition runnable s w :=
  closed all s w program true core /\ initial_stores s w true.

Lemma retained s w t u :
  runnable s w -> coupled all s w program true t u -> runnable t u.
Proof.
  intros [ready good] paired.
  pose proof (fixed_layout _ _ _ _ _ _ _ paired) as same.
  pose proof (fixed_entries _ _ _ _ _ _ _ paired) as entries_ok.
  destruct (matching _ _ _ _ _ _ _ paired eq_refl) as [[safe _] related].
  split.
  - intros addr a [ps rs] provided.
    destruct (ready _ _ _ provided) as
      (m & id & groups & tree & body & owner & C &
       here & entry & corr & small & typed & allowed & found & links).
    exists m,id,groups,tree,body,owner,C. do 6 (split; [assumption|]). split.
    + assert (s_funcs u = s_funcs w) as funcs by exact (f_equal MemoryExecution.functions_of same).
      now rewrite funcs.
    + unfold bindings_match, table_entry.
      rewrite same,entries_ok,(StoreEffects.ceilings _ _ safe). exact links.
  - intros _. split; [exact related|]. split; [exact (StoreEffects.sound _ _ safe)|].
    rewrite (fixed_output _ _ _ _ _ _ _ paired). exact (proj2 (proj2 (good eq_refl))).
Qed.

(* Record the exact reference outcome at the store passed on to the
   next invocation. A live fuel cut and a depth cutoff retain a prefix. *)
Definition observed s w root m addr a args results budget out next u :=
  let n := allowance m addr budget in
  let f := start addr (map word args) (result_tags results) in
  let initial := (tt,w,root,seq.cat (v_to_e_list args) [AI_invoke a]) in
  exists k g callers t cfg,
    prefix all f [] s k g callers t /\
    coupled all s w program true t u /\ final out = t /\
    live all s w program true core root results u g callers cfg /\
    Reference.path core initial cfg /\
    ((n = k /\ out = Err (Exhausted,t) /\ next = billed (fst budget) (snd budget) k) \/
     (k < n /\ step_once all g callers t = Done out /\
       next = billed (fst budget) (snd budget) (S k) /\
       ((length callers = 1023 /\ out = Err (Exhausted,t)) \/
        (exists result, out = FrameExecution.returned t result /\
          (match result with Some vs => map typeof vs = results | None => True end) /\
          Reference.path core initial (tt,u,root,FunctionExecution.result_code result))))).

Lemma observe s w root m addr a args results budget out next :
  agreement all s w program true core root results m addr a args budget ->
  run all addr (map word args) s budget = (out,next) ->
  exists u, observed s w root m addr a args results budget out next u.
Proof.
  intros (result & left & bound & eq & k & g & saved & t & u & cfg &
    steps & paired & active & path & terminal) actual.
  rewrite actual in eq. injection eq as <- ->.
  exists u,k,g,saved,t,cfg.
  split; [exact steps|]. split; [exact paired|].
  assert (finish : final out = t).
  { destruct terminal as [(_ & -> & _)|(_ & _ & [(_ & ->)|(values & -> & _)])]; try reflexivity.
    now destruct values. }
  do 3 (split; [assumption|]).
  destruct terminal as [(used & -> & ->)|(used & stop & done)].
  - left. rewrite Nat.sub_0_r,used. auto.
  - right. split; [lia|]. split; [exact stop|]. split; [f_equal; lia|].
    destruct done as [cut|(values & returned & typed & last)]; [now left|].
    right. exists values. split; [assumption|]. split; [assumption|].
    eapply rt_trans; eassumption.
Qed.

Lemma end_stores s w root m addr a args results budget out next u :
  observed s w root m addr a args results budget out next u ->
  coupled all s w program true (final out) u.
Proof.
  intros (k & g & saved & t & cfg & _ & same & -> & _). exact same.
Qed.

Lemma pages s w t u :
  coupled all s w program true t u -> StoreEffects.budget t = StoreEffects.budget s.
Proof.
  intros paired.
  exact (StoreEffects.balanced _ _ (proj1 (proj1 (matching _ _ _ _ _ _ _ paired eq_refl)))).
Qed.

Theorem dispatch s w root m addr a args results budget out next :
  runnable s w ->
  nth_error all (fst addr) = Some m ->
  program addr a (Tf (map typeof args) results) ->
  run all addr (map word args) s budget = (out,next) ->
  exists u, observed s w root m addr a args results budget out next u /\
    runnable (final out) u.
Proof.
  intros ready loaded provided result.
  pose proof (invoke all s w program true core root results m addr a args budget
    (proj1 ready) (proj2 ready) loaded provided) as agreed.
  destruct (observe _ _ _ _ _ _ _ _ _ _ _ agreed result) as [u execution].
  exists u. split; [exact execution|]. eapply retained; [exact ready|].
  exact (end_stores _ _ _ _ _ _ _ _ _ _ _ _ execution).
Qed.

(* For calls that succeed or trap, the next request can use the very
   store reached by the reduction from the original invocation. *)
Theorem completed s w root m addr a args results budget out next u :
  observed s w root m addr a args results budget out next u ->
  (forall t, out <> Err (Exhausted,t)) ->
  exists result, out = FrameExecution.returned (final out) result /\
    (match result with Some vs => map typeof vs = results | None => True end) /\
    Reference.path core (tt,w,root,seq.cat (v_to_e_list args) [AI_invoke a])
      (tt,u,root,FunctionExecution.result_code result).
Proof.
  intros (k & g & saved & t & cfg & _ & _ & same & _ & _ & done) ok.
  rewrite same. destruct done as [(_ & bad & _)|(_ & _ & _ & [(_ & bad)|result])];
    [contradiction (ok _ bad)|contradiction (ok _ bad)|exact result].
Qed.
End Calls.

Print Assumptions dispatch.
