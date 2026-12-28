(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia.
From Proof Require Import IndexDecoding HostExecution MeteredCalls EntryExecution.
From Proof Require Instantiation Initialization RuntimeImports LinkedStartup Requests
  LinkedRequests RuntimeCorrectness.
Import ListNotations.
Module S := LinkedStartup.
Module Q := Requests.
Local Opaque Nat.pow.

Lemma cut all f prev s k g stack t :
  prefix all f prev s k g stack t ->
  forall n, n <= k -> exists state, evaluate n all f prev s = (Err (Exhausted,state),0).
Proof.
  induction 1; intros [|m] bound; try (eexists; reflexivity); [lia|].
  cbn [evaluate]. rewrite H. apply IHprefix. lia.
Qed.

(* Start with a successful report. During replay the shared allowance
   may run out in any provider, the main start, or a later request. *)
Section Successful.
Variable answer : Q.response.
Variables used pages : nat.

Definition report := Q.Success (answer,used,pages).
Definition replayed n := if lt_dec n used then Q.Failure Exhausted else report.

(* A default run bills each call separately. At the maximum counter
   value we cannot distinguish an exact count from saturation unless
   the original execution had an explicit word-sized bound. *)
Definition accurate limit :=
  used < 2^64 - 1 \/ exists total, limit = Some total /\ total < 2^64.

Definition stable (f : fuel -> Q.report) :=
  forall limit spent, spent < 2^64 -> f (limit,spent) = report ->
    spent <= used < 2^64 /\
    forall n, spent <= n -> (n < used \/ accurate limit) -> f (Some n,spent) = replayed n.

Lemma failure fault : stable (fun _ => Q.Failure fault).
Proof. intros limit spent bound done. discriminate. Qed.

(* Charge one entry, then keep the entire continuation. In particular
   a start trap may be expected and continue into a successful batch. *)
Lemma execute all f s default (k : outcome -> fuel -> Q.report) :
  (forall t b, k (Err (Exhausted,t)) b = Q.Failure Exhausted) ->
  (forall out, stable (k out)) ->
  stable (fun budget =>
    let allowance := match fst budget with Some n => n - snd budget | None => default end in
    let out := evaluate allowance all f [] s in
    let cost := snd budget + (allowance - snd out) in
    k (fst out) (fst budget,cond (ltb cost (2^64)) cost (2^64-1))).
Proof.
  intros exhausted next limit spent bound.
  cbn [fst snd]. set (a := match limit with Some n => n - spent | None => default end).
  destruct (evaluate a all f [] s) as [out left] eqn:run. cbn [fst snd].
  destruct (accounting _ _ _ _ _ _ _ run) as
    [[_ (g & stack & t & _ & ->)]|(cost & g & stack & t & total & path & terminal)].
  { rewrite exhausted. discriminate. }
  rewrite bill. unfold billed. replace (a-left) with (S cost) by lia.
  intro ok. set (charge := spent + S cost) in *.
  destruct (next out limit (Nat.min charge (2^64-1)) ltac:(lia) ok) as [le more].
  split; [unfold charge in *; lia|].
  intros n remaining condition.
  assert (n < used \/ charge <= 2^64-1) as safe.
  { destruct condition as [short|[small|(m & -> & size)]]; [now left|lia|].
    right. unfold charge. unfold a in total. lia. }
  destruct (lt_dec n charge) as [short|enough].
  - destruct (cut _ _ _ _ _ _ _ _ path (n-spent) ltac:(unfold charge in short; lia)) as [u stopped].
    rewrite stopped. cbn [fst]. rewrite exhausted. unfold replayed.
    destruct (lt_dec n used); [reflexivity|lia].
  - assert (charge <= 2^64-1) as fits by lia.
    rewrite Nat.min_l in more by assumption.
    replace (n-spent) with (cost + S (n-charge)) by (unfold charge in *; lia).
    rewrite (resume_prefix _ _ _ _ _ _ _ _ path). cbn [evaluate]. rewrite terminal. cbn [fst snd].
    replace (cost + S (n-charge) - (n-charge)) with (S cost) by lia.
    rewrite bill. unfold billed. fold charge. rewrite Nat.min_l by assumption. apply more; [lia|assumption].
Qed.

Lemma call all addr args s (k : outcome -> fuel -> Q.report) :
  (forall t b, k (Err (Exhausted,t)) b = Q.Failure Exhausted) ->
  (forall out, stable (k out)) ->
  stable (fun b => let '(out,rest) := run all addr args s b in k out rest).
Proof.
  intros exhausted next. unfold run.
  destruct (at_index all _) as [m|]; [|apply next].
  destruct (at_index (funcs m) _) as [[id [ps rs]]|]; [|apply next].
  destruct (code_size _ _) as [size|]; [|apply next].
  cbn [fst snd]. destruct (accepts ps args); [|apply next].
  unfold execution. cbn [cond].
  now apply execute.
Qed.

Lemma requests all main hidden quota items :
  forall s results, stable (fun b => Q.requests all main hidden s b quota results items).
Proof.
  induction items as [|[[name args] selector] items ih]; intros s results.
  - cbn [Q.requests]. intros limit spent bound ok. unfold report in ok. cbn [snd] in ok.
    injection ok as value count size. split; [lia|].
    intros n enough _. unfold replayed. destruct (lt_dec n used); [lia|unfold report; now rewrite value,count,size].
  - cbn [Q.requests fst snd].
    destruct (Q.request_id _ _ _ _) as [id|]; [|apply failure].
    destruct (at_index _ _) as [m|]; [|apply failure].
    destruct args as [xs|].
    + destruct (Q.exported _ _ _) as [i|]; [|apply failure].
      apply call; [reflexivity|]. intros [[t x]|[fault t]]; [apply ih|apply failure].
    + destruct (Q.exported _ _ _) as [i|]; [|apply failure].
      destruct (Q.read_global _ _ _) as [x|]; [apply ih|apply failure].
Qed.

Definition continue (k : list instance -> store -> fuel -> Q.report) r :=
  match r with S.Loaded (all,s,b) => k all s b | S.Failed fault => Q.Failure fault end.

Lemma same f g : (forall b, f b = g b) -> stable g -> stable f.
Proof.
  intros eq ok limit spent cap. rewrite eq. intros ran.
  destruct (ok _ _ cap ran) as [le more]. split; [assumption|].
  intros n enough condition. now rewrite eq,more.
Qed.

Lemma startup all addr s (post : outcome -> fuel -> S.result) k :
  (forall t b, continue k (post (Err (Exhausted,t)) b) = Q.Failure Exhausted) ->
  (forall out, stable (fun b => continue k (post out b))) ->
  stable (fun b => continue k (let '(out,rest) := run all addr [] s b in post out rest)).
Proof.
  intros exhausted next.
  refine (same _ _ _ (call all addr [] s (fun out b => continue k (post out b)) exhausted next)).
  intro b. now destruct (run _ _ _ _ _).
Qed.

Lemma instantiate all s name input mode k :
  (forall instances t, stable (k instances t)) ->
  stable (fun b => continue k (S.instantiate all s b name input mode)).
Proof.
  intros next. unfold S.instantiate.
  destruct input as [[source extra]|]; [|apply failure].
  destruct (RuntimeImports.resolve_imports _ _ _ _ _) as [refs|]; [|destruct mode; first [apply failure|apply next]].
  destruct (Initialization.budget _ _) as [leftover|]; [|apply failure].
  destruct (Initialization.initialize _ _ _ _ _) as [[installed allocated]|];
    [|destruct mode; first [apply failure|apply next]].
  destruct (ModuleValidation.startup extra) as [i|]; [|destruct mode; first [apply failure|apply next]].
  destruct mode; try apply failure.
  all: apply startup; [reflexivity|].
  all: intros [[t x]|[[] t]]; first [apply failure|apply next].
Qed.

Lemma providers plan k : (forall all s, stable (k all s)) ->
  forall all s, stable (fun b => continue k (S.load_providers (all,s,b) plan)).
Proof.
  intros next. induction plan as [|[key item] rest ih]; intros all s; [apply next|].
  cbn [S.load_providers fst snd].
  destruct (Q.provider all key all); [apply failure|].
  destruct item as [input|data|cap].
  - refine (same _ _ _ (instantiate all s key input Instantiation.Success
      (fun a t b => continue k (S.load_providers (a,t,b) rest)) ih)).
    intro b. now destruct (S.instantiate _ _ _ _ _ _) as [[[a t] remaining]|fault].
  - unfold S.input_provider,cond. destruct (ltb _ _); [apply failure|apply ih].
  - unfold S.output_provider. destruct (output s); [apply failure|apply ih].
Qed.

Theorem invoke plan input mode items quota limit :
  LinkedRequests.invoke plan input mode items limit quota = report ->
  forall n, n < used \/ accurate limit ->
    LinkedRequests.invoke plan input mode items (Some n) quota = replayed n.
Proof.
  set (finish := fun all s b =>
    continue (fun a t remaining => Q.requests a (length all) (LinkedRequests.hidden mode) t
      remaining quota [] items) (S.instantiate all s b [] input mode)).
  assert (forall all s, stable (finish all s)) as ok.
  { intros all s. unfold finish. apply instantiate. intros. apply requests. }
  pose proof (providers plan finish ok [] (Initialization.empty quota) limit 0
    ltac:(apply Nat.neq_0_lt_0, Nat.pow_nonzero; discriminate)) as run.
  intros success n. exact (proj2 (run success) n (Nat.le_0_l n)).
Qed.

End Successful.

(* Replay the public relation from the very same input bytes. The
   smaller-budget result remains exact even at a saturated counter. *)
Module R := RuntimeCorrectness.

Theorem minimum inputs input mode items limit quota answer used pages :
  R.behavior inputs input mode items limit quota (Q.Success (answer,used,pages)) ->
  forall n, n < used \/ accurate used limit ->
    forall reply, R.behavior inputs input mode items (Some n) quota reply <->
      reply = replayed answer used pages n.
Proof.
  destruct (R.from_bytes inputs input) as (plan & main & _ & _ & _ & run).
  intros success n condition reply.
  apply (proj1 (proj2 (run limit quota) mode items)) in success.
  rewrite (proj1 (proj2 (run (Some n) quota) mode items)),
    (invoke _ _ _ _ _ _ _ _ _ success n condition).
  split; apply eq_sym.
Qed.
