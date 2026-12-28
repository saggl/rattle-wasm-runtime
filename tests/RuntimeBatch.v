(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia.
From Wasm Require Import datatypes operations interpreter_func.
From Proof Require Import IndexDecoding HostExecution MeteredCalls EntryExecution.
From Proof Require LinkedStartup LinkedRequests Requests RuntimeCycle RuntimeInstruction
  RuntimeImports LinkedAllocation LinkedStores Initialization Instantiation
  CapabilitySafety MixedCalls MixedLinking MixedBatch.
Import ListNotations interpreter_func.EmptyHost.
Module C := CapabilitySafety.
Module K := MixedLinking.
Module Q := Requests.
Module S := LinkedStartup.
Module R := LinkedRequests.
Local Opaque Nat.pow Nat.div Nat.modulo.

(* Specialize the same translated equations at all three call sites.
   A provider and the main module can each run a start function. *)
Definition run := RuntimeCycle.run RuntimeInstruction.call_instruction.
Definition instantiate := Eval unfold S.instantiate_with in (S.instantiate_with run).
Definition providers := Eval unfold S.load_with in (S.load_with instantiate).
Definition requests := Eval unfold Q.requests_with in (Q.requests_with run).
Definition invoke := Eval unfold R.invoke_with in (R.invoke_with providers instantiate requests).

Section Comparison.
Variables (plan : C.sources) (quota : nat).

(* Invalid addresses and arguments stop before the first charged step.
   For an accepted call the loader supplies the matching typed entry. *)
Lemma call all addr args s budget :
  C.confined plan quota all s -> K.loaded all s -> Q.words64 args ->
  run all addr args s budget = EntryExecution.run all addr args s budget.
Proof.
  intros safe ready words.
  destruct (K.check_args all addr args) eqn:ok.
  - destruct (K.assemble _ _ ready) as (w & p & complete & [linked view] & _).
    destruct (proj1 (K.arguments all s w p addr args (proj1 (proj2 (proj2 ready)))
      complete linked words) ok) as (a & vs & results & <- & entry).
    exact (proj1 (MixedCalls.without_fuel all s w p plan quota
      (Build_frame [] (Build_instance [] [] [] [] [])) results addr a vs linked safe view entry) budget).
  - rewrite (K.reject _ _ _ _ _ ok).
    unfold K.check_args,signature in ok. unfold run,RuntimeCycle.run.
    rewrite lookup. destruct (nth_error all _) as [m|]; [rewrite lookup|reflexivity].
    destruct (nth_error (funcs m) _) as [[id [ps rs]]|]; [|reflexivity].
    destruct (code_size _ _); [|reflexivity]. cbn [snd] in ok. now rewrite ok.
Qed.

Lemma start all s budget key input mode :
  C.confined plan quota all s -> K.loaded all s -> C.admissible input ->
  instantiate all s budget key input mode = S.instantiate all s budget key input mode.
Proof.
  intros safe ready valid. destruct input as [[source extra]|]; [|reflexivity].
  unfold instantiate,S.instantiate.
  destruct (RuntimeImports.resolve_imports _ _ _ _ _) as [imports|] eqn:bound; [|reflexivity].
  destruct (Initialization.budget _ _) as [pages|] eqn:fits; [|reflexivity].
  destruct (Initialization.initialize _ _ _ _ _) as [[b t]|] eqn:placed; [|reflexivity].
  set (d := LinkedStores.Declaration key source extra).
  assert (RuntimeImports.install all s d =
    Some (S.append all d b,LinkedAllocation.reserved t pages)) as made.
  { unfold RuntimeImports.install,RuntimeImports.imports,Initialization.fresh.
    cbn [d LinkedStores.source LinkedStores.sections]. now rewrite bound,fits,placed. }
  pose proof (C.before_start _ _ _ _ d _ _ safe valid made) as confined.
  pose proof (proj1 (K.allocated _ _ d _ _ ready valid made)) as installed.
  destruct mode; [| |reflexivity]; destruct (ModuleValidation.startup extra) as [i|]; try reflexivity.
  all: match goal with
       | |- context [run ?next ?addr [] ?state ?budget0] =>
           now rewrite (call next addr [] state budget0 confined installed (Forall_nil _))
       end.
Qed.

Variable limit : option nat.

Lemma load items : Forall C.suitable items ->
  forall prior all s budget, plan = prior ++ items -> length all = length prior ->
    C.session_ok plan quota limit (all,s,budget) -> K.loaded all s ->
    providers (all,s,budget) items = S.load_providers (all,s,budget) items.
Proof.
  intros good. induction good as [|[key item] rest valid tail ih];
    intros prior all s budget layout len safe ready; [reflexivity|].
  assert (single : Forall C.suitable [(key,item)]) by now repeat constructor.
  rewrite MixedBatch.cons_provider. cbn [providers fst snd].
  destruct (Q.provider all key all) eqn:fresh.
  { cbn [S.load_providers fst snd]. now rewrite fresh. }
  assert (same : match item with
    | S.WasmModule input => instantiate all s budget key input Instantiation.Success
    | S.Bytes data => S.input_provider (all,s,budget) key data
    | S.Sink cap => S.output_provider (all,s,budget) key cap
    end = S.load_providers (all,s,budget) [(key,item)]).
  { cbn [S.load_providers fst snd]. rewrite fresh.
    destruct item as [input|data|cap].
    - rewrite (start _ _ _ key input _ (proj1 safe) ready valid).
      now destruct (S.instantiate _ _ _ _ _ _) as [[[? ?] ?]|].
    - now destruct (S.input_provider _ _ _) as [[[? ?] ?]|].
    - now destruct (S.output_provider _ _ _) as [[[? ?] ?]|]. }
  rewrite same. destruct (S.load_providers _ _) as [[[next t] remaining]|fault] eqn:added; [|reflexivity].
  destruct (C.providers plan quota limit _ single prior all s budget _
    (ex_intro _ rest layout) len safe added) as [after size].
  apply (ih (prior ++ [(key,item)])); [now rewrite <- app_assoc|now rewrite app_length|exact after|].
  exact (K.providers plan quota limit _ single prior all s budget _
    (ex_intro _ rest layout) len safe ready added).
Qed.

Lemma batch all main hidden items : Forall Q.supplied items ->
  forall s budget results, C.session_ok plan quota limit (all,s,budget) -> K.loaded all s ->
    requests all main hidden s budget quota results items =
    Q.requests all main hidden s budget quota results items.
Proof.
  intros words. induction words as [|[[key args] target] rest valid tail ih];
    intros s budget results safe ready; [reflexivity|].
  cbn [requests Q.requests fst snd].
  destruct (Q.request_id _ _ _ _) as [id|]; [|reflexivity].
  destruct (at_index _ _) as [m|]; [|reflexivity].
  destruct args as [xs|]; destruct (Q.exported _ _ _) as [i|]; try reflexivity.
  - rewrite (call _ _ xs _ _ (proj1 safe) ready valid).
    destruct (EntryExecution.run _ _ _ _ _) as [[[t v]|[fault t]] remaining] eqn:ran; [|reflexivity].
    apply ih; [exact (proj1 (C.call _ _ _ _ _ _ _ _ _ _ safe ran))|].
    exact (K.returned _ _ _ _ _ _ _ _ _ ready (proj1 safe) valid ran).
  - destruct (Q.read_global _ _ _); [now apply ih|reflexivity].
Qed.

Theorem exact input mode items :
  Forall C.suitable plan -> C.admissible input -> Forall Q.supplied items ->
  invoke plan input mode items limit quota = R.invoke plan input mode items limit quota.
Proof.
  intros good valid words. unfold invoke,R.invoke.
  assert (C.session_ok plan quota limit ([],Initialization.empty quota,(limit,0))) as initial
    by (split; [apply C.initial|apply C.fresh_fuel]).
  pose proof (K.empty quota) as empty.
  pose proof (load _ good [] [] _ _ eq_refl eq_refl initial empty) as same.
  unfold fuel in same. rewrite same.
  destruct (S.load_providers _ _) as [[[all s] budget]|fault] eqn:loaded; [|reflexivity].
  pose proof (proj1 (C.providers plan quota limit plan good [] [] _ _ _
    (ex_intro _ [] (eq_sym (app_nil_r plan))) eq_refl initial loaded)) as safe.
  pose proof (K.providers plan quota limit plan good [] [] _ _ _
    (ex_intro _ [] (eq_sym (app_nil_r plan))) eq_refl initial empty loaded) as ready.
  rewrite (start _ _ _ [] input mode (proj1 safe) ready valid).
  destruct (S.instantiate _ _ _ _ _ _) as [[[next t] remaining]|fault] eqn:made; [|reflexivity].
  apply batch; [exact words|exact (proj1 (C.instantiate _ _ _ _ _ _ _ _ _ _ safe valid made))|].
  exact (K.started _ _ _ _ _ _ _ _ _ _ safe ready valid made).
Qed.
End Comparison.
