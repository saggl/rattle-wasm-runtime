(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia.
From Wasm Require Import datatypes operations opsem.
From Proof Require Import HostExecution MeteredCalls.
From Proof Require MixedExecution CapabilitySafety StoreEffects.
Import ListNotations.
Module M := MixedExecution.
Module C := CapabilitySafety.
Module E := StoreEffects.
Local Opaque Nat.pow Nat.div Nat.modulo.

(* Project just the attempted host calls, in order, from the metered
   evaluator. Do not infer the events from a final byte string. *)
Definition event := (nat * nat)%type.
Definition record all f (rest : list event) :=
  let id := fst (address f) in
  match nth_error all id with
  | None => rest
  | Some m =>
    match code m with
    | Wasm _ => rest
    | _ => (M.host_address all id,C.argument f) :: rest
    end
  end.

Fixpoint events n all f prev s :=
  match n with
  | 0 => []
  | S k => record all f
      (match step_once all f prev s with
       | Done _ => []
       | More g saved t => events k all g saved t
       end)
  end.

(* Every event is justified in one WasmCert host store. The host state
   of each invocation is the channel left by its predecessor. *)
Inductive replay (w : wasm_store) : channel -> list event -> channel -> Prop :=
| empty c : replay w c [] c
| invoke c a h i r mid rest final :
    nth_error (s_funcs w) a = Some (M.closure h) ->
    apply_host c w (HostExecution.signature h) h [VAL_int32 i] mid (Some (w,r)) ->
    (forall f, reduce (host_instance:=byte_host) c w f
      [AI_basic (BI_const (VAL_int32 i)); AI_invoke a] mid w f (result_to_stack r)) ->
    (r = result_trap -> rest = []) ->
    replay w mid rest final ->
    replay w c ((a,index i) :: rest) final
| full a x cap data :
    nth_error (s_funcs w) a = Some (M.closure None) ->
    x < 256 -> length data = cap ->
    replay w (Some (cap,data)) [(a,x)] (Some (cap,data))
| oversized c a h x :
    nth_error (s_funcs w) a = Some (M.closure h) -> 2 ^ 32 <= x ->
    replay w c [(a,x)] c.

Lemma returned prev out : after (host prev out) = E.final_store out.
Proof. destruct out as [[s [v|]]|[fault s]],prev; reflexivity. Qed.

Lemma append_host all id s h x out prev rest final :
  M.application all id s h x out ->
  (forall value, host prev out = Done value -> rest = []) ->
  replay (M.registry all) (output (after (host prev out))) rest final ->
  replay (M.registry all) (output s) ((M.host_address all id,x)::rest) final.
Proof.
  intros [installed [(i & <- & valid)|[large ->]]] stop path.
  - rewrite returned in path. unfold M.typed in valid.
    destruct (response out) as [[mid r]|] eqn:reply.
    + destruct (valid (M.registry all)) as [applied reduce].
      eapply invoke; [exact installed|exact applied|intros; now apply reduce| |].
      * intros ->. destruct out as [[t [v|]]|[[] t]]; try discriminate. eapply stop. reflexivity.
      * assert (mid = output (E.final_store out)) as channel.
        { destruct out as [[t [v|]]|[[] t]]; try discriminate; now injection reply as <- <-. }
        now rewrite channel.
    + destruct valid as (-> & -> & byte & cap & data & current & size).
      rewrite (stop _ eq_refl) in path |- *. inversion path; subst.
      cbn [E.final_store]. rewrite current. now apply full.
  - rewrite (stop _ eq_refl) in path |- *. inversion path; subst.
    eapply oversized; eassumption.
Qed.

Lemma prepend plan all f prev s move rest final :
  M.step plan all f prev s move ->
  (forall value, move = Done value -> rest = []) ->
  replay (M.registry all) (output (after move)) rest final ->
  replay (M.registry all) (output s) (record all f rest) final.
Proof.
  intros step stop path. unfold record.
  destruct step as [here|m bodies move here impl safe ran [_ unchanged]|
    m data here impl source app|m cap data here impl source current app]; rewrite here.
  - assumption.
  - rewrite impl. now rewrite unchanged in path.
  - rewrite impl. exact (append_host _ _ _ _ _ _ _ _ _ app stop path).
  - rewrite impl. exact (append_host _ _ _ _ _ _ _ _ _ app stop path).
Qed.

Theorem execution plan quota all n :
  forall f prev s, C.confined plan quota all s ->
    replay (M.registry all) (output s) (events n all f prev s)
      (output (E.final_store (fst (evaluate n all f prev s)))).
Proof.
  induction n as [|n ih]; intros f prev s safe; [constructor|].
  pose proof (M.next_step plan all quota f prev s safe) as step.
  cbn [events evaluate]. destruct (step_once all f prev s) as [g saved t|out] eqn:move.
  - eapply prepend; [exact step|discriminate|].
    apply ih. eapply M.advance; eassumption.
  - eapply prepend; [exact step|reflexivity|constructor].
Qed.

Definition recorded plan quota limit :=
  forall all s budget, C.stage plan quota limit (all,s,budget) ->
    forall n f prev,
      replay (M.registry all) (output s) (events n all f prev s)
        (output (E.final_store (fst (evaluate n all f prev s)))).

Corollary staged plan quota limit :
  Forall C.suitable plan -> recorded plan quota limit.
Proof.
  intros valid all s budget stage n f prev.
  exact (execution _ _ _ _ _ _ _ (proj1 (C.stages _ _ _ _ valid stage))).
Qed.
