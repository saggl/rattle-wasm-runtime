(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia.
From Wasm Require Import datatypes operations opsem.
From Proof Require Import HostExecution MeteredCalls EntryExecution.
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

(* Vary only the supplied input bytes, after installation. Name lookup,
   function addresses and signatures stay fixed. Only the first run
   determines which offsets must agree, including failed reads. *)
Section Inputs.
Variable replacement : list nat -> list nat.

Definition replace_input m :=
  linked (name m) (types m) (funcs m)
    (match code m with Input _ => Input (replacement (name m)) | other => other end)
    (exports m) (refs m).

Definition agrees all (log : list event) :=
  forall id m data x, nth_error all id = Some m -> code m = Input data ->
    In (M.host_address all id,x) log ->
    nth_error data x = nth_error (replacement (name m)) x.

Lemma addresses all id :
  M.host_address (map replace_input all) id = M.host_address all id.
Proof.
  unfold M.host_address. rewrite firstn_map.
  induction (firstn id all) as [|m rest ih]; [reflexivity|].
  cbn [map flat_map]. rewrite !app_length,ih.
  unfold M.handles. cbn [replace_input code]. now destruct (code m).
Qed.

Lemma recorded_same all f rest :
  record (map replace_input all) f rest = record all f rest.
Proof.
  unfold record. rewrite nth_error_map,addresses.
  destruct (nth_error all _) as [m|]; [|reflexivity].
  cbn [option_map replace_input code]. now destruct (code m).
Qed.

Lemma enter_same all addr f prev s :
  enter (map replace_input all) addr f prev s = enter all addr f prev s.
Proof. unfold enter. rewrite nth_error_map. now destruct (nth_error all _). Qed.

Lemma call_same all m f prev s op i :
  call (map replace_input all) m f prev s op i = call all m f prev s op i.
Proof.
  assert (forall k, resolve (map replace_input all) m (entries s) i k =
                    resolve all m (entries s) i k) as same.
  { intros k. unfold resolve. destruct (table (refs m)) as [t|]; [|reflexivity].
    destruct (slot _ _ _) as [addr|]; [|reflexivity].
    destruct (nth_error (types m) i); [|reflexivity].
    unfold matches,MeteredCalls.signature. rewrite nth_error_map. now destruct (nth_error all _). }
  unfold call. rewrite enter_same,same.
  destruct (resolve all m (entries s) i (StoreViews.get_or (operands f) 0 0 mod 2 ^ 32));
    [now rewrite enter_same|reflexivity].
Qed.

Lemma same_step all f prev s rest :
  agrees all (record all f rest) ->
  step_once (map replace_input all) f prev s = step_once all f prev s.
Proof.
  intros view. unfold step_once. rewrite nth_error_map.
  destruct (nth_error all (fst (address f))) as [[key ts fs impl ex b]|] eqn:here; [|reflexivity].
  cbn [option_map replace_input code name]. destruct impl as [bodies|data|]; [| |reflexivity].
  - destruct (nth_error bodies _) as [body|]; [|reflexivity].
    destruct (nth_error (snd body) _) as [[op bs]|]; [|reflexivity].
    unfold instruction. rewrite call_same. reflexivity.
  - specialize (view _ _ data (C.argument f) here eq_refl).
    unfold record in view. rewrite here in view. specialize (view (or_introl eq_refl)).
    cbn [name] in view. unfold C.argument in view. rewrite !C.read_exact.
    unfold C.read_result. now rewrite <- view.
Qed.

Theorem unread all n :
  forall f prev s,
    agrees all (events n all f prev s) ->
    evaluate n (map replace_input all) f prev s = evaluate n all f prev s /\
    events n (map replace_input all) f prev s = events n all f prev s.
Proof.
  induction n as [|n ih]; intros f prev s view; [now split|].
  cbn [events] in view. cbn [evaluate events]. rewrite recorded_same,(same_step _ _ _ _ _ view).
  destruct (step_once all f prev s) as [g saved t|out]; [|now split].
  assert (agrees all (events n all g saved t)) as tail.
  { intros id m data x here impl seen. apply (view id m data x here impl).
    unfold record. cbn zeta. destruct (nth_error all (fst (address f))) as [current|]; [|exact seen].
    destruct (code current); cbn [In]; auto. }
  destruct (ih g saved t tail) as [result log]. now rewrite log.
Qed.

(* Transfer the result to the linked call, including its initial entry
   checks, default or shared allowance and saturating usage counter. *)
Corollary unread_call all m addr id ps rs args s budget size :
  nth_error all (fst addr) = Some m ->
  nth_error (funcs m) (snd addr) = Some (id,(ps,rs)) ->
  code_size (code m) (snd addr) = Some size ->
  accepts ps args = true ->
  agrees all (events (allowance m addr budget) all (start addr args rs) [] s) ->
  run (map replace_input all) addr args s budget = run all addr args s budget.
Proof.
  intros here found body valid view.
  assert (nth_error (map replace_input all) (fst addr) = Some (replace_input m)) as other
    by now rewrite nth_error_map,here.
  assert (code_size (code (replace_input m)) (snd addr) = Some size) as body'.
  { cbn [replace_input code]. destruct (code m); exact body. }
  rewrite (entry _ _ _ _ _ _ _ _ _ _ other found body' valid),
          (entry _ _ _ _ _ _ _ _ _ _ here found body valid).
  assert (allowance (replace_input m) addr budget = allowance m addr budget) as same.
  { unfold allowance. destruct budget. now rewrite (sized _ _ _ body'),(sized _ _ _ body). }
  destruct budget as [limit spent]. unfold expected. cbn zeta.
  now rewrite same,(proj1 (unread _ _ _ _ _ view)).
Qed.
End Inputs.

Definition recorded plan quota limit :=
  forall all s budget, C.stage plan quota limit (all,s,budget) ->
    forall n f prev,
      let log := events n all f prev s in
      let result := evaluate n all f prev s in
      replay (M.registry all) (output s) log (output (E.final_store (fst result))) /\
      forall replacement, agrees replacement all log ->
        evaluate n (map (replace_input replacement) all) f prev s = result /\
        events n (map (replace_input replacement) all) f prev s = log.

Corollary staged plan quota limit :
  Forall C.suitable plan -> recorded plan quota limit.
Proof.
  intros valid all s budget stage n f prev. split.
  - exact (execution _ _ _ _ _ _ _ (proj1 (C.stages _ _ _ _ valid stage))).
  - intros replacement. apply unread.
Qed.
