(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia ZArith.
From Wasm Require Import datatypes operations opsem.
From Proof Require Import IndexDecoding HostExecution MeteredCalls EntryExecution.
From Proof Require CapabilitySafety BindingSafety StoreEffects LinkedStartup GuestTransitions IntegerSteps.
Import ListNotations.
Module C := CapabilitySafety.
Module S := LinkedStartup.
Module E := StoreEffects.
Local Opaque Nat.pow Nat.div Nat.modulo.

(* Project just the installed host functions, in provider order. The
   projection stays fixed through nested calls. Extending the linked
   instances cannot change the address of an earlier host function. *)
Definition handles m : list (option (list nat)) :=
  match code m with Wasm _ => [] | Input data => [Some data] | Output => [None] end.

Definition closure (h : option (list nat)) :=
  FC_func_host (HostExecution.signature h) h.

Definition registry all : wasm_store :=
  Build_store_record (map closure (flat_map handles all)) [] [] [].

Definition host_address all id := length (flat_map handles (firstn id all)).

Lemma installed all id m h :
  nth_error all id = Some m -> handles m = [h] ->
  forall more, nth_error (s_funcs (registry (all ++ more))) (host_address all id) = Some (closure h).
Proof.
  intros here one more. unfold registry,host_address. cbn [s_funcs].
  rewrite nth_error_map. f_equal.
  revert id here. induction all as [|a rest ih]; intros [|id] here; try discriminate.
  - injection here as ->. cbn [firstn app flat_map]. now rewrite one.
  - cbn [firstn app flat_map]. rewrite app_length,nth_error_app2 by lia.
    rewrite Nat.add_comm,Nat.add_sub. now apply ih.
Qed.

(* On any store containing the same capability, WasmCert permits the
   corresponding invocation. Exhaustion has no matching Core reduction. *)
Definition typed s h i out :=
  match response out with
  | None => h = None /\ out = Err (Exhausted,s) /\ index i < 256 /\
      exists cap data, output s = Some (cap,data) /\ length data = cap
  | Some (c,r) =>
      forall w : wasm_store, apply_host (output s) w (HostExecution.signature h) h
        [VAL_int32 i] c (Some (w,r)) /\
      forall f a, nth_error (s_funcs w) a = Some (closure h) ->
        reduce (host_instance:=byte_host) (output s) w f
          [AI_basic (BI_const (VAL_int32 i)); AI_invoke a] c w f (result_to_stack r)
  end.

Definition application all id s h x out :=
  let a := host_address all id in
  nth_error (s_funcs (registry all)) a = Some (closure h) /\
  ((exists i, index i = x /\ typed s h i out) \/
   (2 ^ 32 <= x /\ out = Err (Trap,s))).

Lemma i32 x : x < 2 ^ 32 -> exists i, index i = x.
Proof.
  intros small. exists (Wasm_int.Int32.repr (Z.of_nat x)).
  symmetry. exact (IntegerSteps.A32.no_wrap _ small).
Qed.

(* Keep Coq from expanding the literal in the translated provider check
   into a unary natural number. *)
Lemma buffer_size : S 4294967295 = 2^32.
Proof.
  cbv beta iota delta [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  apply Nat2Z.inj. rewrite Nat2Z.inj_pow.
  repeat first [rewrite Nat2Z.inj_succ | rewrite Nat.tail_mul_spec | rewrite Nat2Z.inj_mul].
  reflexivity.
Qed.

Lemma buffer_limit : 4294967295 < 2 ^ 32.
Proof. unfold lt. rewrite buffer_size. apply Nat.le_refl. Qed.

Lemma reference s h i c r :
  supplied h -> response (request s h i) = Some (c,r) ->
  forall w : wasm_store, apply_host (output s) w (HostExecution.signature h) h
    [VAL_int32 i] c (Some (w,r)) /\
  forall f a, nth_error (s_funcs w) a = Some (FC_func_host (HostExecution.signature h) h) ->
    reduce (host_instance:=byte_host) (output s) w f
      [AI_basic (BI_const (VAL_int32 i)); AI_invoke a] c w f (result_to_stack r).
Proof.
  intros bytes reply w. split.
  - apply host_iff; auto.
  - intros f a installed. now apply (invoke_host s w f a h i c r bytes installed reply).
Qed.

Lemma read_application all id m s data x :
  nth_error all id = Some m -> code m = Input data ->
  C.octets data -> length data <= 4294967295 ->
  application all id s (Some data) x (C.read_result s data x).
Proof.
  intros here impl good size. split.
  { rewrite <- (app_nil_r all) at 1. apply (installed _ _ _ _ here). unfold handles. now rewrite impl. }
  destruct (lt_dec x (2^32)) as [small|large].
  2: { right. split; [lia|]. unfold C.read_result.
       assert (length data <= x) by (pose proof buffer_limit; lia).
       now rewrite (proj2 (nth_error_None _ _) H). }
  left. destruct (i32 _ small) as [i <-]. exists i. split; [reflexivity|]. unfold C.read_result,typed.
  destruct (nth_error data (index i)) as [n|] eqn:hit.
  - cbn [response]. apply (reference s (Some data) i); [exact good|]. cbn [request]. now rewrite (read_hit _ _ _ _ hit).
  - apply nth_error_None in hit. cbn [response]. apply (reference s (Some data) i); [exact good|].
    cbn [request]. now rewrite (read_miss _ _ _ hit).
Qed.

Lemma write_application all id m s cap data x :
  nth_error all id = Some m -> code m = Output ->
  output s = Some (cap,data) -> length data <= cap ->
  application all id s None x (C.write_result s cap data x).
Proof.
  intros here impl current bound. split.
  { rewrite <- (app_nil_r all) at 1. apply (installed _ _ _ _ here). unfold handles. now rewrite impl. }
  destruct (lt_dec x (2^32)) as [small|large].
  2: { right. split; [lia|]. unfold C.write_result.
       assert (256 <= x) by (change (2 ^ 8 <= x); transitivity (2 ^ 32); [apply Nat.pow_le_mono_r|]; lia).
       now rewrite (proj2 (Nat.ltb_ge _ _) H). }
  left. destruct (i32 _ small) as [i <-]. exists i. split; [reflexivity|]. unfold C.write_result,typed.
  destruct (Nat.ltb (index i) 256) eqn:byte.
  - apply Nat.ltb_lt in byte.
    destruct (Nat.ltb (length data) cap) eqn:room.
    + cbn [response]. apply (reference s None i); [exact I|]. unfold request,write,cond,ltb.
      now rewrite current,room,(proj2 (Nat.ltb_ge 255 (index i)) ltac:(lia)).
    + apply Nat.ltb_ge in room. split; [reflexivity|]. split; [reflexivity|].
      split; [assumption|]. exists cap,data. split; [assumption|lia].
  - apply Nat.ltb_ge in byte. cbn [response]. apply (reference s None i); [exact I|].
    unfold request,write,cond,ltb. rewrite current,(proj2 (Nat.ltb_lt 255 (index i)) ltac:(lia)). cbn [response]. now rewrite current.
Qed.

(* Relate the fetched instruction to its effect before composing
   nested calls. End-of-body returns and fuel cuts remain distinct. *)
Definition guest all m (bodies : list body) f prev s move :=
  match nth_error bodies (snd (address f)) with
  | None => Done (Err (Unsupported,s)) = move
  | Some fn =>
    match nth_error (snd fn) (pc f) with
    | None => leave (operands f) prev s = move
    | Some ins => GuestTransitions.action all m (snd fn) f prev s ins move
    end
  end.

Lemma guest_exact all m bodies f prev s move :
  nth_error all (fst (address f)) = Some m -> code m = Wasm bodies ->
  (guest all m bodies f prev s move <-> step_once all f prev s = move).
Proof.
  intros here impl. unfold guest,step_once. rewrite here,impl.
  destruct (nth_error bodies _) as [fn|]; [|reflexivity].
  destruct (nth_error (snd fn) _) as [ins|]; [apply GuestTransitions.action_exact|reflexivity].
Qed.

Section Transitions.
Variables (plan : C.sources) (all : list instance).
Inductive step (f : activation) (prev : list activation) (s : store) : transition -> Prop :=
| missing :
    nth_error all (fst (address f)) = None -> step f prev s (Done (Err (Unsupported,s)))
| execute m bodies move :
    nth_error all (fst (address f)) = Some m -> code m = Wasm bodies ->
    BindingSafety.safe (refs m) bodies ->
    guest all m bodies f prev s move -> BindingSafety.framed m s (after move) ->
    step f prev s move
| read_byte m data :
    nth_error all (fst (address f)) = Some m -> code m = Input data ->
    nth_error plan (fst (address f)) = Some (name m,S.Bytes data) ->
    application all (fst (address f)) s (Some data) (C.argument f) (C.read_result s data (C.argument f)) ->
    step f prev s (host prev (C.read_result s data (C.argument f)))
| write_byte m cap data :
    nth_error all (fst (address f)) = Some m -> code m = Output ->
    nth_error plan (fst (address f)) = Some (name m,S.Sink cap) ->
    output s = Some (cap,data) ->
    application all (fst (address f)) s None (C.argument f) (C.write_result s cap data (C.argument f)) ->
    step f prev s (host prev (C.write_result s cap data (C.argument f))).

Lemma next_step quota f prev s :
  C.confined plan quota all s -> step f prev s (step_once all f prev s).
Proof.
  intros safe. destruct (nth_error all (fst (address f))) as [m|] eqn:here.
  2: { unfold step_once. rewrite here. now constructor. }
  pose proof (C.authorize _ _ _ f prev _ safe m here) as effect.
  pose proof (C.granted _ _ _ _ safe _ _ here) as grant.
  unfold C.permitted in grant. destruct (code m) as [bodies|data|] eqn:impl.
  - eapply execute; [exact here|exact impl|exact grant| |exact effect].
    now apply (guest_exact _ _ _ _ _ _ _ here impl).
  - destruct effect as (source & valid & ->).
    eapply read_byte; [exact here|assumption|assumption|].
    exact (read_application _ _ _ _ _ _ here impl valid (proj2 (proj2 grant))).
  - destruct effect as (cap & data & source & current & ->).
    eapply write_byte; [exact here|assumption|assumption|assumption|].
    exact (write_application _ _ _ _ _ _ _ here impl current (C.capacity _ _ _ _ safe _ _ current)).
Qed.

Lemma replay_step quota f prev s next :
  C.confined plan quota all s -> step f prev s next -> step_once all f prev s = next.
Proof.
  intros safe move. destruct move as [here|m bodies move here impl valid ran effect|
    m data here impl source app|m cap data here impl source current app].
  - unfold step_once. now rewrite here.
  - now apply (guest_exact _ _ _ _ _ _ _ here impl).
  - pose proof (C.authorize _ _ _ f prev _ safe m here) as effect.
    rewrite impl in effect. tauto.
  - pose proof (C.authorize _ _ _ f prev _ safe m here) as effect.
    rewrite impl in effect. destruct effect as (q & buf & _ & same & done).
    rewrite current in same. now injection same as <- <-.
Qed.

(* Index by available fuel, result and unused fuel. A zero cut neither
   dispatches a host operation nor loses preceding changes to the store. *)
Inductive trace : nat -> activation -> list activation -> store -> outcome -> nat -> Prop :=
| cut f prev s : trace 0 f prev s (Err (Exhausted,s)) 0
| stop n f prev s out : step f prev s (Done out) -> trace (S n) f prev s out n
| more n f prev s g saved t out left :
    step f prev s (More g saved t) -> trace n g saved t out left ->
    trace (S n) f prev s out left.

Lemma advance quota f prev s g saved t :
  C.confined plan quota all s -> step_once all f prev s = More g saved t ->
  C.confined plan quota all t.
Proof.
  intros safe move. apply (C.preserve _ _ _ _ _ safe).
  pose proof (proj2 (step_safe all f prev s)) as invariant.
  rewrite move in invariant. apply (invariant s). split; [|auto].
  apply E.initial; [exact (C.images _ _ _ _ safe)|exact (C.capacity _ _ _ _ safe)].
Qed.

Theorem trace_exact quota n f prev s out left :
  C.confined plan quota all s ->
  (trace n f prev s out left <-> evaluate n all f prev s = (out,left)).
Proof.
  intros safe. split.
  - intros path. induction path; [reflexivity| |].
    + cbn [evaluate]. now rewrite (replay_step _ _ _ _ _ safe H).
    + pose proof (replay_step _ _ _ _ _ safe H) as move.
      cbn [evaluate]. rewrite move. apply IHpath. eapply advance; eassumption.
  - revert f prev s safe. induction n as [|n ih]; intros f prev s safe.
    + intros [= <- <-]. constructor.
    + pose proof (next_step _ f prev _ safe) as move.
      cbn [evaluate]. destruct (step_once _ _ _ _) as [g saved t|done] eqn:next.
      * intros result. eapply more; [exact move|apply ih; [eapply advance; eassumption|assumption]].
      * intros [= <- <-]. now apply stop.
Qed.
End Transitions.

(* Fail before charging for a bad entry. Once admitted, even the final
   failing instruction consumes a step. Only a fuel cut leaves no step. *)
Definition invocation plan all addr args s budget answer :=
  let reject := (Err (Unsupported,s),budget) = answer in
  match nth_error all (fst addr) with
  | Some m =>
    match nth_error (funcs m) (snd addr), code_size (code m) (snd addr) with
    | Some (_, (ps,rs)), Some _ =>
      if accepts ps args then
        let n := allowance m addr budget in
        exists out left,
          trace plan all n (start addr args rs) [] s out left /\
          (out,billed (fst budget) (snd budget) (n - left)) = answer
      else reject
    | _,_ => reject
    end
  | None => reject
  end.

Theorem invocation_exact plan quota all addr args s budget answer :
  C.confined plan quota all s ->
  (invocation plan all addr args s budget answer <-> run all addr args s budget = answer).
Proof.
  intros safe. unfold invocation.
  destruct (nth_error all (fst addr)) as [m|] eqn:here;
    [|unfold run; now rewrite lookup,here].
  destruct (nth_error (funcs m) (snd addr)) as [[id [ps rs]]|] eqn:found;
    [|unfold run; now rewrite lookup,here,lookup,found].
  destruct (code_size (code m) (snd addr)) as [size|] eqn:body;
    [|unfold run; now rewrite lookup,here,lookup,found,body].
  destruct (accepts ps args) eqn:valid;
    [|unfold run; now rewrite lookup,here,lookup,found,body,valid].
  rewrite (entry _ _ _ _ _ _ _ _ _ _ here found body valid).
  destruct budget as [limit spent]. unfold expected.
  set (n := allowance m addr (limit,spent)).
  destruct (evaluate n all (start addr args rs) [] s) as [out left] eqn:done.
  cbn [fst snd]. rewrite bill. split.
  - intros (other & rest & path & result).
    apply (trace_exact _ _ _ _ _ _ _ _ _ safe) in path.
    rewrite done in path. now injection path as <- <-.
  - intros result. exists out,left. split; [|exact result].
    now apply (trace_exact _ _ _ _ _ _ _ _ _ safe).
Qed.
