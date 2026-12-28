(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith.
From Proof Require CoreModule LinkedStartup LinkedRequests Requests CapabilitySafety MixedBatch RuntimeBatch ReadIsolation
  HostHistory Command MixedExecution MachineTrace MixedCalls MixedLinking MixedAllocation CheckedModule.
Import ListNotations.
Module S := LinkedStartup.
Module R := LinkedRequests.
Module C := CapabilitySafety.
Module Q := Requests.
Local Opaque Nat.pow.

(* Pin each accepted binary to the module described by the Core grammar.
   The same provider plan is used for every request and resource limit. *)
Definition admission raw item :=
  S.validates raw item /\
  (S.checked item <> None <-> exists wasm, CoreModule.valid (snd raw) wasm) /\
  (forall wasm, CoreModule.valid (snd raw) wasm -> exists d, item = S.Decoded d wasm true).

Definition supplied (raw : list nat * C.source) item :=
  match raw with
  | (key,C.Binary bytes) =>
      exists m, admission (key,bytes) m /\ item = S.guest_input m
  | (key,C.Buffer bytes) => item = (key,S.Bytes (IndexDecoding.bytes bytes))
  | (key,C.Writer cap) => item = (key,S.Sink cap)
  end.

Lemma exact_plan inputs plan :
  Forall2 C.supplied inputs plan <-> Forall2 supplied inputs plan.
Proof.
  split; intros pairs; induction pairs as [|[key raw] item inputs plan given _ ih];
    constructor; try assumption.
  - inversion given; subst; try reflexivity.
    eexists. split; [split; [eassumption|now apply CoreModule.decision]|reflexivity].
  - destruct raw; cbn [supplied] in given.
    + destruct given as (m & [ok _] & ->). now constructor.
    + subst. constructor.
    + subst. constructor.
Qed.

Lemma unique_plan inputs plan other :
  Forall2 supplied inputs plan -> Forall2 supplied inputs other -> plan = other.
Proof.
  intros checked. revert other. induction checked as [|[key raw] item inputs plan grant _ ih];
    intros other same; inversion same as [|? another ? rest source tail]; subst; [reflexivity|].
  f_equal; [|now apply ih]. destruct raw; cbn [supplied] in grant,source; try congruence.
  destruct grant as (a & [ok _] & ->),source as (b & [valid _] & ->).
  now rewrite (S.unique_submission _ _ _ ok valid).
Qed.

Definition binaries (inputs : list (list nat * list Byte.byte)) :=
  map (fun '(key,raw) => (key,C.Binary raw)) inputs.

Lemma binary_plan inputs providers :
  Forall2 S.validates inputs providers ->
  Forall2 supplied (binaries inputs) (map S.guest_input providers).
Proof.
  intros validated. induction validated as [|[key raw] item inputs providers ok _ ih];
    constructor; try assumption.
  exists item. split; [split; [exact ok|now apply CoreModule.decision]|reflexivity].
Qed.

(* On a Wasm-only plan, the same answer additionally has a derivation
   using WasmCert stores, frames and the explicit Core instruction rules.
   The raw arguments supplied by the CLI are 64-bit words. *)
Definition guest_comparison inputs plan main :=
  forall raw, inputs = binaries raw ->
    exists providers, Forall2 S.validates raw providers /\ plan = map S.guest_input providers /\
      forall root mode items limit pages reply,
        Forall Q.supplied items ->
        MixedBatch.batch plan (S.checked main) mode items limit pages reply ->
        R.comparison providers main root mode items limit pages reply.

Lemma guest_exact inputs plan input main :
  Forall2 supplied inputs plan -> Forall C.suitable plan -> S.validates ([],input) main ->
  guest_comparison inputs plan main.
Proof.
  intros pairs good valid raw ->.
  destruct (R.from_bytes raw input) as (providers & m & checked & ok & runs).
  pose proof (unique_plan _ _ _ pairs (binary_plan _ _ checked)) as same.
  rewrite (S.unique_submission _ _ _ ok valid) in runs.
  exists providers. split; [assumption|]. split; [assumption|].
  intros root mode items limit pages reply words path.
  apply (MixedBatch.batch_exact _ _ _ _ _ _ _ good (C.checked _ _ _ valid)) in path.
  rewrite <- path,same. now apply runs.
Qed.

Definition behavior inputs input mode items limit pages reply :=
  exists plan main, Forall2 supplied inputs plan /\ admission ([],input) main /\
    MixedBatch.batch plan (S.checked main) mode items limit pages reply.

Lemma fixed_plan inputs input plan main mode items limit pages reply :
  Forall2 supplied inputs plan -> admission ([],input) main ->
  (behavior inputs input mode items limit pages reply <->
    MixedBatch.batch plan (S.checked main) mode items limit pages reply).
Proof.
  intros checked decision. split.
  - intros (other & m & sources & [ok _] & execution).
    now rewrite (unique_plan _ _ _ checked sources),(S.unique_submission _ _ _ (proj1 decision) ok).
  - intros path. now exists plan,main.
Qed.

Record protections plan pages limit : Prop := {
  suitable : Forall C.suitable plan;
  permissions : C.guarded plan pages limit;
  isolation : ReadIsolation.isolated plan pages limit;
  initialization : MixedAllocation.isolated plan pages limit;
  host_calls : HostHistory.recorded plan pages limit;
  linking : MixedLinking.linked plan pages limit;
  simulations : MixedCalls.simulated plan pages limit;
  traces : forall all s budget, C.stage plan pages limit (all,s,budget) ->
    forall n f prev out left, MixedExecution.trace plan all n f prev s out left <->
      MachineTrace.Witness all f prev s n (out,left)
}.

Definition command_result inputs input mode items limit pages result :=
  exists report, behavior inputs input mode items limit pages report /\
    Command.recover result = Some report.

(* No decoding, successful linking, termination or sufficiency of fuel
   is assumed. The iff covers all failures as well as successful reports. *)
Theorem from_bytes inputs input :
  exists plan main,
    Forall2 supplied inputs plan /\ admission ([],input) main /\
    guest_comparison inputs plan main /\
    forall limit pages, protections plan pages limit /\
      forall mode items,
        let actual := R.invoke plan (S.checked main) mode items limit pages in
        (forall reply, behavior inputs input mode items limit pages reply <-> actual = reply) /\
        (forall result, command_result inputs input mode items limit pages result <->
          Command.command actual = result) /\
        C.report plan pages limit actual /\ C.limits inputs pages limit actual.
Proof.
  destruct (C.supplied_plan inputs) as (plan & paired & good).
  destruct (S.submit [] input) as [main valid].
  pose proof (proj1 (exact_plan _ _) paired) as checked.
  pose proof (C.checked _ _ _ valid) as approved.
  assert (admission ([],input) main) as decision by (split; [exact valid|now apply CoreModule.decision]).
  exists plan,main. split; [assumption|]. split; [assumption|].
  split; [exact (guest_exact _ _ _ _ checked good valid)|].
  intros limit pages. split.
  { constructor.
    - exact good.
    - now apply C.guards.
    - now apply ReadIsolation.staged.
    - now apply MixedAllocation.staged.
    - now apply HostHistory.staged.
    - now apply MixedLinking.staged.
    - now apply MixedCalls.staged.
    - intros all s budget path n f prev out left. rewrite MachineTrace.exact.
      exact (MixedExecution.trace_exact _ _ _ _ _ _ _ _ _ (proj1 (C.stages _ _ _ _ good path))). }
  intros mode items actual.
  assert (forall reply, behavior inputs input mode items limit pages reply <-> actual = reply) as reports.
  { intros reply. rewrite (fixed_plan _ _ _ _ _ _ _ _ _ checked decision).
    now apply MixedBatch.batch_exact. }
  split; [exact reports|]. split.
  - intros result. rewrite Command.exact. split.
    + intros (report & path & received). now rewrite (proj1 (reports _) path).
    + intros received. exists actual. split; [now apply reports|assumption].
  - pose proof (C.invocation _ _ pages limit mode items good approved) as result.
    exact (conj result (C.within_limits _ _ _ _ _ paired result)).
Qed.

Corollary deterministic inputs input mode items limit pages :
  exists! reply, behavior inputs input mode items limit pages reply.
Proof.
  destruct (from_bytes inputs input) as (plan & main & _ & _ & _ & run).
  destruct (proj2 (run limit pages) mode items) as [exact _].
  exists (R.invoke plan (S.checked main) mode items limit pages).
  split; [now apply exact|intros reply; now apply exact].
Qed.

Corollary public inputs input mode items limit pages :
  exists! result, command_result inputs input mode items limit pages result.
Proof.
  destruct (deterministic inputs input mode items limit pages) as (report & ran & only).
  exists (Command.command report). split.
  - exists report. split; [assumption|now apply Command.exact].
  - intros result (other & path & received). rewrite (only _ path). now apply Command.exact.
Qed.

(* Compute both provider and main payloads from the actual input lists.
   The plan in from_bytes is a witness for this computation. *)
Definition prepare (source : list nat * Command.provider) :=
  let '(key,item) := source in
  (key,match item with
       | Command.WasmModule raw => S.WasmModule (CheckedModule.checked_module raw)
       | Command.Bytes raw => S.Bytes raw
       | Command.Sink cap => S.Sink cap
       end).

Definition invoke sources raw :=
  RuntimeBatch.invoke (map prepare sources) (CheckedModule.checked_module raw).

Lemma computed_plan inputs plan :
  Forall2 supplied inputs plan -> map prepare (map Command.encode inputs) = plan.
Proof.
  induction 1 as [|[key item] provider inputs plan grant _ ih]; [reflexivity|].
  cbn [map]. rewrite ih. f_equal.
  destruct item as [raw|raw|cap]; cbn [supplied] in grant; try now subst.
  destruct grant as (m & [ok _] & ->).
  unfold S.guest_input. cbn [Command.encode prepare].
  rewrite (CheckedModule.matches key raw m ok).
  f_equal. exact (proj1 ok).
Qed.

(* Only the lengths and limits crossing the native interface need to
   fit. The general execution theorem still quantifies over all budgets. *)
Definition capacities (sources : list (list nat * Command.provider)) (items : list Q.request) pages :=
  length items < 2 ^ 64 /\ pages < 2 ^ 64 /\
  forall key cap, In (key,Command.Sink cap) sources -> cap < 2 ^ 64.

Lemma report_fits inputs plan input mode items limit pages reply :
  Forall Q.supplied items ->
  MixedBatch.batch plan input mode items limit pages reply ->
  C.limits inputs pages limit reply ->
  capacities (map Command.encode inputs) items pages -> Command.ReportFits reply.
Proof.
  intros supplied replay limits (count & quota & sinks).
  destruct reply as [[[[values|data] steps] used]|fault]; [| |exact I].
  - destruct (MixedBatch.results _ _ _ _ _ _ _ _ _ supplied replay) as (vs & -> & size).
    destruct limits as [spent [_ [bound _]]]. cbn [Command.ReportFits].
    split.
    + unfold Command.Words. apply Command.bounded.
      * apply Nat.neq_0_lt_0,Nat.pow_nonzero. discriminate.
      * exact (proj2 (EntryExecution.argument_words vs)).
    + rewrite map_length. exact (conj (Nat.le_lt_trans _ _ _ size count)
        (conj spent (Nat.le_lt_trans _ _ _ bound quota))).
  - destruct limits as [spent [_ [bound (i & key & cap & writer & size & good)]]].
    cbn [Command.ReportFits]. split.
    + unfold Command.Octets. apply Command.bounded; [apply Nat.lt_0_succ|exact good].
    + split; [|exact (conj spent (Nat.le_lt_trans _ _ _ bound quota))].
      apply (Nat.le_lt_trans _ _ _ size). apply (sinks key).
      exact (in_map Command.encode _ _ (nth_error_In _ _ writer)).
Qed.

(* Apply the execution theorem directly to the natural-number vectors
   in the Rattle contract. Neither bytes nor arguments are truncated. *)
Theorem from_prepared sources raw items :
  Command.Prepared sources raw items ->
  exists inputs input plan main,
    sources = map Command.encode inputs /\ raw = IndexDecoding.bytes input /\
    Forall Q.supplied items /\ Forall2 supplied inputs plan /\ admission ([],input) main /\
    map prepare sources = plan /\ CheckedModule.checked_module raw = S.checked main /\
    guest_comparison inputs plan main /\
    forall limit pages, protections plan pages limit /\
      forall mode,
        let actual := invoke sources raw mode items limit pages in
        (forall reply, MixedBatch.batch plan (S.checked main) mode items limit pages reply <->
          actual = reply) /\
        (forall result, command_result inputs input mode items limit pages result <->
          Command.command actual = result) /\
        C.report plan pages limit actual /\ C.limits inputs pages limit actual /\
        (capacities sources items pages -> Command.ReportFits actual).
Proof.
  intros prepared. apply Command.prepared in prepared as (providers & bytes & words).
  set (inputs := map Command.decode sources) in *.
  set (input := ContextDecoding.unpack raw) in *.
  destruct (from_bytes inputs input) as (plan & main & paired & decision & guests & run).
  assert (map prepare sources = plan) as providers_ok by
    (rewrite providers; now apply computed_plan).
  assert (CheckedModule.checked_module raw = S.checked main) as main_ok by
    (rewrite bytes; exact (CheckedModule.matches _ _ _ (proj1 decision))).
  exists inputs,input,plan,main. do 8 (split; [assumption|]).
  unfold invoke. rewrite providers_ok,main_ok.
  intros limit pages. destruct (run limit pages) as [safe reports]. split; [assumption|].
  intro mode.
  rewrite (RuntimeBatch.exact plan pages limit _ mode items
    (suitable _ _ _ safe) (C.checked _ _ _ (proj1 decision)) words).
  destruct (reports mode items) as [behavior_exact [result [ok limits]]].
  assert (forall reply, MixedBatch.batch plan (S.checked main) mode items limit pages reply <->
    R.invoke plan (S.checked main) mode items limit pages = reply) as replay.
  { intros reply. rewrite <- (fixed_plan _ _ _ _ _ _ _ _ _ paired decision). apply behavior_exact. }
  do 4 (split; [assumption|]). rewrite providers.
  exact (report_fits _ _ _ _ _ _ _ _ words (proj2 (replay _) eq_refl) limits).
Qed.
