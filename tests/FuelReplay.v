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

(* Track the least shared limit even for a trap or rejection, where
   there is no public counter. Above the saturation point each call
   starts with the clipped bill, so the required limit is the largest
   unclipped charge encountered along the way. *)
Definition cap := 2^64 - 1.
Definition within (limit : option nat) spent :=
  forall total, limit = Some total -> spent <= total.
Definition counted (report : Q.report) need :=
  match report with
  | Q.Success (_,used,_) => used = Nat.min need cap
  | Q.Failure _ => True
  end.
Definition at_limit report need n := if lt_dec n need then Q.Failure Exhausted else report.

Section Replay.
Variable report : Q.report.

Definition stable (f : fuel -> Q.report) :=
  forall limit spent, spent <= cap -> within limit spent ->
    report <> Q.Failure Exhausted -> f (limit,spent) = report ->
    exists need, spent <= need /\ within limit need /\ counted report need /\
      forall n, spent <= n -> f (Some n,spent) = at_limit report need n.

Lemma failure fault : stable (fun _ => Q.Failure fault).
Proof.
  intros limit spent bound fits _ <-. exists spent.
  split; [apply Nat.le_refl|]. split; [assumption|]. split; [exact I|].
  intros n enough. unfold at_limit. destruct (lt_dec n spent); [lia|reflexivity].
Qed.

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
  intros exhausted next limit spent bound fits settled.
  cbn [fst snd]. set (a := match limit with Some n => n - spent | None => default end).
  destruct (evaluate a all f [] s) as [out left] eqn:run. cbn [fst snd].
  destruct (accounting _ _ _ _ _ _ _ run) as
    [[_ (g & stack & t & _ & ->)]|(cost & g & stack & t & total & path & terminal)].
  { rewrite exhausted. congruence. }
  rewrite bill. unfold billed. replace (a-left) with (S cost) by lia.
  intro ok. set (charge := spent + S cost) in *.
  assert (within limit charge) as inside.
  { intros n eq. specialize (fits n eq). subst limit. unfold charge,a in *. lia. }
  destruct (next out limit (Nat.min charge cap) (Nat.le_min_r _ _)
    (fun n eq => Nat.le_trans _ _ _ (Nat.le_min_l _ _) (inside n eq)) settled ok)
    as (need & start & finish & count & more).
  exists (Nat.max charge need). split; [unfold charge; lia|]. split.
  { intros n eq. apply Nat.max_lub; auto. }
  split.
  { unfold counted in *. destruct report as [[[value used] pages]|]; [|exact I].
    rewrite count. lia. }
  intros n remaining. unfold at_limit.
  destruct (lt_dec n charge) as [short|enough].
  - destruct (cut _ _ _ _ _ _ _ _ path (n-spent) ltac:(unfold charge in short; lia)) as [u stopped].
    rewrite stopped. cbn [fst]. rewrite exhausted. destruct (lt_dec n _); [reflexivity|lia].
  - replace (n-spent) with (cost + S (n-charge)) by (unfold charge in *; lia).
    rewrite (resume_prefix _ _ _ _ _ _ _ _ path). cbn [evaluate]. rewrite terminal. cbn [fst snd].
    replace (cost + S (n-charge) - (n-charge)) with (S cost) by lia.
    rewrite bill. unfold billed. fold charge cap. rewrite more by lia.
    unfold at_limit. destruct (lt_dec n need), (lt_dec n (Nat.max charge need)); try reflexivity; lia.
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
  - cbn [Q.requests]. intros limit spent bound fits _ <-. exists spent.
    split; [apply Nat.le_refl|]. split; [assumption|]. split.
    + cbn [counted snd]. now rewrite Nat.min_l.
    + intros n enough. unfold at_limit. destruct (lt_dec n spent); [lia|reflexivity].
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
  intros eq ok limit spent bound fits settled. rewrite eq. intros ran.
  destruct (ok _ _ bound fits settled ran) as (need & lower & upper & count & more).
  exists need. do 3 (split; [assumption|]). intros n enough. now rewrite eq,more.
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
  report <> Q.Failure Exhausted ->
  LinkedRequests.invoke plan input mode items limit quota = report ->
  exists need, within limit need /\ counted report need /\
    forall n, LinkedRequests.invoke plan input mode items (Some n) quota = at_limit report need n.
Proof.
  set (finish := fun all s b =>
    continue (fun a t remaining => Q.requests a (length all) (LinkedRequests.hidden mode) t
      remaining quota [] items) (S.instantiate all s b [] input mode)).
  assert (forall all s, stable (finish all s)) as ok.
  { intros all s. unfold finish. apply instantiate. intros. apply requests. }
  intros settled success.
  destruct (providers plan finish ok [] (Initialization.empty quota) limit 0 (Nat.le_0_l _)
    (fun n _ => Nat.le_0_l _) settled success) as (need & _ & upper & count & replay).
  exists need. split; [assumption|]. split; [assumption|]. intro n. exact (replay n (Nat.le_0_l _)).
Qed.

End Replay.

Module R := RuntimeCorrectness.

Theorem threshold inputs input mode items limit quota report :
  report <> Q.Failure Exhausted ->
  R.behavior inputs input mode items limit quota report ->
  exists need, within limit need /\ counted report need /\
    forall n reply, R.behavior inputs input mode items (Some n) quota reply <->
      reply = at_limit report need n.
Proof.
  destruct (R.from_bytes inputs input) as (plan & main & _ & _ & _ & run).
  intros settled done.
  apply (proj1 (proj2 (run limit quota) mode items)) in done.
  destruct (invoke _ _ _ _ _ _ _ settled done) as (need & upper & count & more).
  exists need. split; [assumption|]. split; [assumption|].
  intros n reply. rewrite (proj1 (proj2 (run (Some n) quota) mode items)), more.
  split; apply eq_sym.
Qed.

Definition replayed answer used pages := at_limit (Q.Success (answer,used,pages)) used.
Definition accurate used limit :=
  used < cap \/ exists total, limit = Some total /\ total < 2^64.

(* Replay the public relation from the very same input bytes. The
   smaller-budget result remains exact even at a saturated counter. *)
Theorem minimum inputs input mode items limit quota answer used pages :
  R.behavior inputs input mode items limit quota (Q.Success (answer,used,pages)) ->
  forall n, n < used \/ accurate used limit ->
    forall reply, R.behavior inputs input mode items (Some n) quota reply <->
      reply = replayed answer used pages n.
Proof.
  intros success n condition reply.
  destruct (threshold _ _ _ _ _ _ (Q.Success (answer,used,pages)) ltac:(discriminate) success)
    as (need & fits & count & more).
  rewrite more. unfold replayed,at_limit. cbn [counted] in count.
  destruct (lt_dec n need), (lt_dec n used); try reflexivity.
  - destruct condition as [short|[small|(total & -> & bound)]]; try lia.
    specialize (fits total eq_refl). unfold cap in *. lia.
  - lia.
Qed.

(* No prior run is required. With fixed inputs and page quota, this
   classifies all explicit u64 fuel limits, including zero and MAX. *)
Theorem all_limits inputs input mode items quota :
  (forall n, n <= cap -> forall reply,
    R.behavior inputs input mode items (Some n) quota reply <-> reply = Q.Failure Exhausted) \/
  (exists need report, need <= cap /\ report <> Q.Failure Exhausted /\ counted report need /\
    forall n reply, R.behavior inputs input mode items (Some n) quota reply <->
      reply = at_limit report need n).
Proof.
  destruct (R.deterministic inputs input mode items (Some cap) quota) as (report & top & only).
  assert (forall r : Q.report, {r = Q.Failure Exhausted} + {r <> Q.Failure Exhausted}) as classify.
  { intros [answer|[]]; first [left; reflexivity|right; discriminate]. }
  destruct (classify report) as [->|settled].
  - left. intros n bound reply.
    destruct (R.deterministic inputs input mode items (Some n) quota) as (r & ran & unique).
    destruct (classify r) as [->|settled].
    + split; [intro path; symmetry; now apply unique|now intros ->].
    + destruct (threshold _ _ _ _ _ _ _ settled ran) as (need & fits & _ & more).
      specialize (fits n eq_refl).
      exfalso. apply settled. symmetry. apply only. apply more.
      unfold at_limit. destruct (lt_dec cap need); [lia|reflexivity].
  - right. destruct (threshold _ _ _ _ _ _ _ settled top) as (need & fits & count & more).
    exists need,report. exact (conj (fits cap eq_refl) (conj settled (conj count more))).
Qed.
