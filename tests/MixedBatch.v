(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia.
From Proof Require Import IndexDecoding HostExecution MeteredCalls EntryExecution.
From Proof Require LinkedStartup LinkedRequests Requests Initialization StoreEffects
  LinkedStores Instantiation CapabilitySafety MixedExecution.
Import ListNotations Instantiation (Success, StartTrap, LinkFailure).
Module C := CapabilitySafety.
Module M := MixedExecution.
Module S := LinkedStartup.
Module R := LinkedRequests.
Module Q := Requests.
Module L := LinkedStores.
Module E := StoreEffects.
Local Opaque Nat.pow Nat.div Nat.modulo.

(* Compose relations without picking a witness or assuming progress. *)
Lemma bind_exact {A} (p k : A -> Prop) actual :
  (forall a, p a <-> actual = a) ->
  ((exists a, p a /\ k a) <-> k actual).
Proof.
  intros exact. split.
  - intros (a & derivation & result). now rewrite (proj1 (exact _) derivation).
  - intros result. exists actual. split; [now apply exact|assumption].
Qed.

Section Execution.
Variable plan : C.sources.

Definition startup all s budget id b extra mode reply :=
  match mode with
  | LinkFailure => S.Failed Unsupported = reply
  | _ =>
    match ModuleValidation.startup extra with
    | None => S.idle all s budget mode = reply
    | Some i =>
      exists result,
        M.invocation plan all (Q.func_addr id (functions b) i) [] s budget result /\
        S.response all (fst result) (snd result) mode = reply
    end
  end.

Lemma startup_exact quota all s budget id b extra mode reply :
  C.confined plan quota all s ->
  (startup all s budget id b extra mode reply <-> S.installed all s budget id b extra mode = reply).
Proof.
  intros safe. unfold startup,S.installed.
  destruct mode; [| |reflexivity]; destruct (ModuleValidation.startup extra) as [i|]; try reflexivity.
  all: rewrite (bind_exact _ _ _ (fun a => M.invocation_exact plan _ _ _ _ _ _ a safe));
    now destruct (run _ _ _ _ _).
Qed.

Definition instantiate all s budget key (input : S.payload) mode reply :=
  match input with
  | None => S.Failed Unsupported = reply
  | Some (source,extra) =>
    let d := L.Declaration key source extra in
    match C.prepare all s d with
    | C.Rejected => S.missing all s budget mode = reply
    | C.Short => S.Failed Exhausted = reply
    | C.Ready b t => startup (S.append all d b) t budget (length all) b extra mode reply
    end
  end.

Lemma instantiate_exact quota all s budget key input mode reply :
  C.confined plan quota all s -> C.admissible input ->
  (instantiate all s budget key input mode reply <-> S.instantiate all s budget key input mode = reply).
Proof.
  intros safe valid. destruct input as [[source extra]|]; [|reflexivity].
  unfold instantiate. set (d := L.Declaration key source extra).
  change (S.instantiate all s budget key (Some (source,extra)) mode) with (S.load all s budget d mode).
  pose proof (C.prepared all s budget d mode) as prepared.
  destruct (C.prepare all s d) as [| |b t]; try now rewrite prepared.
  destruct prepared as [made ->]. apply (startup_exact quota).
  exact (C.before_start _ _ _ _ d _ _ safe valid made).
Qed.

(* Each provider name must be new. A first failure discards the suffix.
   The final unnamed module is exempt from the name check. *)
Definition provider (state : S.session) (item : list nat * S.provider) reply :=
  let '(all,s,budget) := state in
  let '(key,source) := item in
  if in_dec (list_eq_dec Nat.eq_dec) key (map name all)
  then S.Failed Unsupported = reply
  else match source with
  | S.WasmModule input => instantiate all s budget key input Success reply
  | S.Bytes data => S.input_provider state key data = reply
  | S.Sink cap => S.output_provider state key cap = reply
  end.

Lemma provider_exact quota all s budget item reply :
  C.confined plan quota all s -> C.suitable item ->
  (provider (all,s,budget) item reply <-> S.load_providers (all,s,budget) [item] = reply).
Proof.
  intros safe valid. destruct item as [key source]. cbn [provider S.load_providers fst snd].
  destruct (in_dec _ _ _) as [old|new].
  - destruct (Q.provider all key all) eqn:hit; [reflexivity|].
    apply S.fresh in hit. contradiction.
  - rewrite (proj2 (S.fresh all key all) new).
    destruct source as [input|data|cap].
    + rewrite (instantiate_exact quota _ _ _ _ _ _ _ safe valid).
      now destruct (S.instantiate _ _ _ _ _ _) as [[[? ?] ?]|].
    + now destruct (S.input_provider _ _ _) as [[[? ?] ?]|].
    + now destruct (S.output_provider _ _ _) as [[[? ?] ?]|].
Qed.

Fixpoint providers state items reply :=
  match items with
  | [] => S.Loaded state = reply
  | item :: rest =>
    exists result, provider state item result /\
      match result with
      | S.Failed fault => S.Failed fault = reply
      | S.Loaded next => providers next rest reply
      end
  end.

Lemma cons_provider state item rest :
  S.load_providers state (item :: rest) =
    match S.load_providers state [item] with
    | S.Failed fault => S.Failed fault
    | S.Loaded next => S.load_providers next rest
    end.
Proof.
  destruct state as [[all s] budget]. cbn [S.load_providers].
  destruct (Q.provider _ _ _); [reflexivity|].
  match goal with
  | |- context [match ?r with S.Failed _ => _ | S.Loaded _ => _ end] =>
    now destruct r as [[[? ?] ?]|]
  end.
Qed.

Lemma providers_exact quota limit items :
  Forall C.suitable items ->
  forall prior all s budget reply,
    plan = prior ++ items -> length all = length prior ->
    C.session_ok plan quota limit (all,s,budget) ->
    (providers (all,s,budget) items reply <-> S.load_providers (all,s,budget) items = reply).
Proof.
  intros good. induction good as [|item rest valid tail ih];
    intros prior all s budget reply layout len safe; [reflexivity|].
  cbn [providers]. rewrite cons_provider.
  rewrite (bind_exact _ _ _ (fun a => provider_exact _ _ _ _ item a (proj1 safe) valid)).
  destruct (S.load_providers _ _) as [[[next t] remaining]|fault] eqn:loaded; [|reflexivity].
  assert (Forall C.suitable [item]) as one by now repeat constructor.
  destruct (C.providers plan quota limit _ one prior all s budget _ (ex_intro _ rest layout)
    len safe loaded) as [after size].
  apply (ih (prior ++ [item])); [now rewrite <- app_assoc|now rewrite app_length|exact after].
Qed.

(* Charge the pages in all distinct memory objects, including those
   grown during startup. A writer replaces the numeric result list. *)
Definition success s (budget : fuel) results :=
  let answer := match output s with
    | None => Q.Numbers results
    | Some (_,data) => Q.Written data
    end in
  Q.Success (answer,snd budget,E.allocated (memories s)).

Fixpoint requests all main hidden s budget results (items : list Q.request) reply :=
  match items with
  | [] => success s budget results = reply
  | (key,args,selector) :: rest =>
    match R.lookup_field all main hidden selector key (R.kind args) with
    | None => Q.Failure Unsupported = reply
    | Some (id,m,i) =>
      match args with
      | None =>
        match Q.read_global (global_refs (refs m)) (globals s) i with
        | None => Q.Failure Unsupported = reply
        | Some x => requests all main hidden s budget (results ++ [x]) rest reply
        end
      | Some xs =>
        exists result, M.invocation plan all (Q.func_addr id (functions (refs m)) i) xs s budget result /\
          match fst result with
          | Err (fault,_) => Q.Failure fault = reply
          | Ok (t,value) =>
              requests all main hidden t (snd result) (Q.append_result results value) rest reply
          end
      end
    end
  end.

Lemma requests_exact quota limit all main hidden items reply :
  forall s budget results,
    C.session_ok plan quota limit (all,s,budget) ->
    (requests all main hidden s budget results items reply <->
      Q.requests all main hidden s budget quota results items = reply).
Proof.
  induction items as [|[[key args] selector] rest ih]; intros s budget results safe.
  - pose proof (C.total _ _ _ _ (proj1 safe)) as total. unfold E.budget in total.
    cbn [requests Q.requests success].
    now replace (quota - pages_left s) with (E.allocated (memories s)) by lia.
  - cbn [requests]. rewrite R.request.
    destruct (R.lookup_field _ _ _ _ _ _) as [[[id m] i]|]; [|reflexivity].
    destruct args as [xs|].
    + rewrite (bind_exact _ _ _ (fun a => M.invocation_exact plan _ _ _ _ _ _ a (proj1 safe))).
      destruct (run _ _ _ _ _) as [[[t v]|[fault t]] remaining] eqn:ran; [|reflexivity].
      apply ih. exact (proj1 (C.call _ _ _ _ _ _ _ _ _ _ safe ran)).
    + destruct (Q.read_global _ _ _); [now apply ih|reflexivity].
Qed.

Definition batch input mode items limit quota reply :=
  exists loaded, providers ([],Initialization.empty quota,(limit,0)) plan loaded /\
    match loaded with
    | S.Failed fault => Q.Failure fault = reply
    | S.Loaded (all,s,budget) =>
      exists result, instantiate all s budget [] input mode result /\
        match result with
        | S.Failed fault => Q.Failure fault = reply
        | S.Loaded (next,t,remaining) =>
            requests next (length all) (R.hidden mode) t remaining [] items reply
        end
    end.

Theorem batch_exact input mode items limit quota reply :
  Forall C.suitable plan -> C.admissible input ->
  (batch input mode items limit quota reply <-> R.invoke plan input mode items limit quota = reply).
Proof.
  intros good valid. unfold batch,R.invoke.
  assert (C.session_ok plan quota limit ([],Initialization.empty quota,(limit,0))) as initial
    by (split; [apply C.initial|apply C.fresh_fuel]).
  rewrite (bind_exact _ _ _ (fun a =>
    providers_exact _ _ _ good [] [] _ _ a eq_refl eq_refl initial)).
  destruct (S.load_providers _ _) as [[[all s] budget]|fault] eqn:loaded; [|reflexivity].
  pose proof (proj1 (C.providers plan quota limit plan good [] [] _ _ _
    (ex_intro _ [] (eq_sym (app_nil_r plan))) eq_refl initial loaded)) as safe.
  rewrite (bind_exact _ _ _ (fun a => instantiate_exact _ _ _ _ _ _ _ a (proj1 safe) valid)).
  destruct (S.instantiate _ _ _ _ _ _) as [[[next t] remaining]|fault] eqn:made; [|reflexivity].
  apply (requests_exact quota limit). exact (proj1 (C.instantiate _ _ _ _ _ _ _ _ _ _ safe valid made)).
Qed.
End Execution.
