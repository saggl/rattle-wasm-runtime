(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import Strings.String List Arith Lia NArith.
From Wasm Require Import datatypes operations interpreter_func.
From Proof Require Import IndexDecoding HostExecution MeteredCalls EntryExecution.
From Proof Require LinkedStartup LinkedRequests Requests Initialization StoreEffects
  LinkedStores Instantiation CapabilitySafety MixedExecution MixedLinking MixedCalls MixedData MixedImports
  MixedAllocation MemoryGrowth StateAccess.
Import ListNotations Instantiation (Success, StartTrap, LinkFailure).
Module B := MixedImports.
Module K := MixedLinking.
Module D := MixedData.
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

Definition related all s w p :=
  K.covers all p /\ MixedCalls.ready all s w p /\ D.paired_store all s w.

(* For each start, obtain an initial store from the loader and replay
   the call for every possible caller frame. *)
Definition start_call all addr s budget reply :=
  exists w p, related all s w p /\
    forall root, exists u m a,
      nth_error all (fst addr) = Some m /\ p addr a (Tf [] []) /\
      MixedCalls.observed all s w p plan root [] m addr a [] budget reply u.

Lemma start_call_exact quota all addr s budget reply :
  C.confined plan quota all s -> K.loaded all s ->
  signature all addr = Some (TypingBridge.Indexed.tags_of (Tf [] [])) ->
  (start_call all addr s budget reply <-> run all addr [] s budget = reply).
Proof.
  intros safe ready sig. split.
  { intros (w & p & (_ & [linked _] & _) & replay).
    destruct (replay (Build_frame [] (Build_instance [] [] [] [] [])))
      as (u & m & a & here & entry & seen).
    exact (MixedCalls.replay all s w p plan quota _ [] m addr a [] budget reply u linked safe here entry seen). }
  intros <-.
  destruct (K.assemble _ _ ready) as (w & p & complete & paired & data).
  exists w,p. split; [now split|]. intros root.
  destruct (K.dispatch plan quota all s w p root addr [] budget
    (proj1 (proj2 (proj2 ready))) complete paired data safe (Forall_nil _))
    as (u & [(denied & _)|(m & a & vs & results & args & here & entry & seen)] & next).
  - exfalso. apply denied. destruct (complete _ _ sig) as (a & entry).
    now exists a,[],[].
  - destruct vs; [|discriminate].
    pose proof (proj1 (MixedCalls.registered_at _ _ _ _ _ _ _ (proj1 paired) entry)) as registered.
    rewrite sig in registered. injection registered as same.
    destruct results; [|discriminate].
    exists u,m,a. now split; [|split].
Qed.

Definition startup all s budget id b extra mode reply :=
  match mode with
  | LinkFailure => S.Failed Unsupported = reply
  | _ =>
    match ModuleValidation.startup extra with
    | None => S.idle all s budget mode = reply
    | Some i =>
      B.through id (functions b) i (fun addr =>
        exists result, start_call all addr s budget result /\
          S.response all (fst result) (snd result) mode = reply)
    end
  end.

Lemma startup_exact quota all s budget id b extra mode reply :
  C.confined plan quota all s -> K.loaded all s ->
  K.startup_ok all id b extra ->
  (startup all s budget id b extra mode reply <-> S.installed all s budget id b extra mode = reply).
Proof.
  intros safe ready starts. unfold startup,S.installed.
  destruct mode; [| |reflexivity]; destruct (ModuleValidation.startup extra) as [i|] eqn:start; try reflexivity.
  all: rewrite B.through_exact, (bind_exact _ _ _ (fun a => start_call_exact quota _ _ _ _ a safe ready (starts _ start)));
    now destruct (run _ _ _ _ _).
Qed.

Definition instantiate all s budget key (input : S.payload) mode reply :=
  match input with
  | None => S.Failed Unsupported = reply
  | Some (source,extra) =>
    let d := L.Declaration key source extra in
    B.choose (B.imports all s d)
      (fun imported =>
        let cost := Initialization.pages (ModuleContext.memory source) in
        if lt_dec (pages_left s) cost then S.Failed Exhausted = reply
        else B.choose (MixedAllocation.allocation (length all) imported s source extra)
          (fun '(b,t) => startup (S.append all d b)
            (LinkedAllocation.reserved t (pages_left s - cost)) budget (length all) b extra mode reply)
          (S.missing all s budget mode = reply))
      (S.missing all s budget mode = reply)
  end.

Lemma instantiate_exact quota all s budget key input mode reply :
  C.confined plan quota all s -> K.loaded all s -> C.admissible input ->
  (instantiate all s budget key input mode reply <-> S.instantiate all s budget key input mode = reply).
Proof.
  intros safe ready valid. destruct input as [[source extra]|]; [|reflexivity].
  unfold instantiate. set (d := L.Declaration key source extra).
  change (S.instantiate all s budget key (Some (source,extra)) mode) with (S.load all s budget d mode).
  pose proof (C.prepared all s budget d mode) as prepared.
  rewrite (B.choice _ _ _ _ (B.exact all s d (K.names _ (proj1 (proj2 (proj2 ready)))))).
  unfold C.prepare in prepared. destruct (RuntimeImports.imports _ _ _) as [imported|];
    [|now rewrite prepared].
  unfold Initialization.budget,cond,ltb in prepared. cbn [d L.source L.sections] in prepared.
  destruct (lt_dec (pages_left s) (Initialization.pages (ModuleContext.memory source))) as [short|fits].
  { rewrite (proj2 (Nat.ltb_lt _ _) short) in prepared. now rewrite prepared. }
  rewrite (proj2 (Nat.ltb_ge _ _) (proj1 (Nat.nlt_ge _ _) fits)) in prepared.
  rewrite (B.choice _ _ _ _ (MixedAllocation.exact (length all) imported s source extra)).
  destruct (Initialization.initialize _ _ _ _ _) as [[b t]|]; [|now rewrite prepared].
  destruct prepared as [made ->].
  destruct (K.allocated _ _ d _ _ ready valid made) as [installed starts].
  apply (startup_exact quota).
  - exact (C.before_start _ _ _ _ d _ _ safe valid made).
  - exact installed.
  - exact (starts b eq_refl).
Qed.

(* The host interface specifies public names and WasmCert signatures.
   Neither provider consumes guest pages, fuel, or a guest table slot. *)
Local Definition label (text : string) := bytes (list_byte_of_string text).
Definition endpoint key h slot :=
  let sig := TypingBridge.Indexed.tags_of (HostExecution.signature h) in
  match h with
  | Some data =>
    linked key [sig] [(0,sig)] (Input data)
      [(label "read"%string,0,0);(label "length"%string,3,0)]
      (bind [] [(slot,StackTyping.tag T_i32,false)] None None)
  | None =>
    linked key [sig] [(0,sig)] Output [(label "write"%string,0,0)] (bind [] [] None None)
  end.

Definition grant all s budget key h vars channel reply :=
  let m := endpoint key h (length (globals s)) in
  let next := all ++ [m] in
  let t := shared (memories s) (pages_left s) vars (entries s) channel in
  HostExecution.supplied h /\
  (forall later, nth_error (s_funcs (M.registry (next ++ later))) (M.host_address next (length all)) =
    Some (M.closure h)) /\
  S.Loaded (next,t,budget) = reply.

Lemma grant_exact all s budget key h vars channel reply :
  HostExecution.supplied h ->
  (grant all s budget key h vars channel reply <->
   S.Loaded (all ++ [endpoint key h (length (globals s))],
     shared (memories s) (pages_left s) vars (entries s) channel,budget) = reply).
Proof.
  intros good. split; [intros (_ & _ & same); exact same|intros same].
  split; [assumption|]. split; [|exact same].
  eapply M.installed.
  - rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
  - destruct h; reflexivity.
Qed.

Definition reader all s budget key data reply :=
  if lt_dec (length data) (2^32) then
    exists i, HostExecution.index i = length data /\
      grant all s budget key (Some data) (globals s ++ [GlobalValues.word (VAL_int32 i)]) (output s) reply
  else S.Failed Unsupported = reply.

Definition writer all s budget key cap reply :=
  match output s with
  | None => grant all s budget key None (globals s) (Some (cap,[])) reply
  | Some _ => S.Failed Unsupported = reply
  end.

Lemma reader_exact all s budget key data reply :
  C.octets data ->
  (reader all s budget key data reply <-> S.input_provider (all,s,budget) key data = reply).
Proof.
  intros good. unfold reader,S.input_provider,cond,ltb.
  pose proof M.buffer_size as limit.
  destruct (lt_dec (length data) (2^32)) as [fits|large].
  2: { now rewrite (proj2 (Nat.ltb_lt 4294967295 (length data)) ltac:(lia)). }
  rewrite (proj2 (Nat.ltb_ge 4294967295 (length data)) ltac:(lia)).
  split.
  - intros (i & size & placed).
    apply (grant_exact _ _ _ _ (Some data) _ _ _ good) in placed.
    change (GlobalValues.word (VAL_int32 i) = length data) in size.
    now rewrite size in placed.
  - intros placed. destruct (M.i32 _ fits) as [i size].
    exists i. split; [exact size|].
    apply grant_exact; [exact good|].
    change (GlobalValues.word (VAL_int32 i) = length data) in size.
    now rewrite size.
Qed.

Lemma writer_exact all s budget key cap reply :
  writer all s budget key cap reply <-> S.output_provider (all,s,budget) key cap = reply.
Proof.
  unfold writer,S.output_provider. destruct (output s); [reflexivity|].
  now apply grant_exact.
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
  | S.Bytes data => reader all s budget key data reply
  | S.Sink cap => writer all s budget key cap reply
  end.

Lemma provider_exact quota all s budget item reply :
  C.confined plan quota all s -> K.loaded all s -> C.suitable item ->
  (provider (all,s,budget) item reply <-> S.load_providers (all,s,budget) [item] = reply).
Proof.
  intros safe ready valid. destruct item as [key source]. cbn [provider S.load_providers fst snd].
  destruct (in_dec _ _ _) as [old|new].
  - destruct (Q.provider all key all) eqn:hit; [reflexivity|].
    apply S.fresh in hit. contradiction.
  - rewrite (proj2 (S.fresh all key all) new).
    destruct source as [input|data|cap].
    + rewrite (instantiate_exact quota _ _ _ _ _ _ _ safe ready valid).
      now destruct (S.instantiate _ _ _ _ _ _) as [[[? ?] ?]|].
    + rewrite (reader_exact _ _ _ _ _ _ valid). now destruct (S.input_provider _ _ _) as [[[? ?] ?]|].
    + rewrite writer_exact. now destruct (S.output_provider _ _ _) as [[[? ?] ?]|].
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
    K.loaded all s ->
    (providers (all,s,budget) items reply <-> S.load_providers (all,s,budget) items = reply).
Proof.
  intros good. induction good as [|item rest valid tail ih];
    intros prior all s budget reply layout len safe ready; [reflexivity|].
  cbn [providers]. rewrite cons_provider.
  rewrite (bind_exact _ _ _ (fun a => provider_exact _ _ _ _ item a (proj1 safe) ready valid)).
  destruct (S.load_providers _ _) as [[[next t] remaining]|fault] eqn:loaded; [|reflexivity].
  assert (Forall C.suitable [item]) as one by now repeat constructor.
  destruct (C.providers plan quota limit _ one prior all s budget _ (ex_intro _ rest layout)
    len safe loaded) as [after size].
  apply (ih (prior ++ [item])); [now rewrite <- app_assoc|now rewrite app_length|exact after|].
  exact (K.providers plan quota limit _ one prior all s budget _ (ex_intro _ rest layout)
    len safe ready loaded).
Qed.

(* Charge the pages in all distinct memory objects, including those
   grown during startup. A writer replaces the numeric result list. *)
Definition pages (ms : list datatypes.memory) :=
  fold_right Nat.add 0 (map (fun mem => N.to_nat (mem_size mem)) ms).

Lemma page_count ms ws : D.images ms ws -> pages ws = E.allocated ms.
Proof.
  revert ws. induction ms as [|m ms ih]; intros [|mem ws] aligned;
    inversion aligned as [|? ? ? ? pair rest]; subst; [reflexivity|].
  change (N.to_nat (mem_size mem) + pages ws = E.count m + E.allocated ms).
  rewrite (MemoryGrowth.page_count mem (E.count m * 65536) (snd m) pair).
  now rewrite StateAccess.pages,Nat2N.id,(ih _ rest).
Qed.

Definition success s (budget : fuel) results used :=
  let answer := match output s with
    | None => Q.Numbers results
    | Some (_,data) => Q.Written data
    end in
  Q.Success (answer,snd budget,used).

Definition get m (words : list nat) i :=
  match nth_error (global_refs (refs m)) i with
  | None => None
  | Some g => nth_error words (fst (fst g))
  end.

Lemma get_exact m words i : get m words i = Q.read_global (global_refs (refs m)) words i.
Proof.
  unfold get,Q.read_global. rewrite lookup.
  destruct (nth_error _ _); [now rewrite lookup|reflexivity].
Qed.

Fixpoint requests all main hidden s budget results (items : list Q.request) reply :=
  match items with
  | [] => success s budget results (E.allocated (memories s)) = reply
  | (key,args,selector) :: rest =>
    B.choose (B.field all (B.target all main hidden selector) key (R.kind args))
      (fun '(id,m,i) =>
      match args with
      | None =>
        match get m (globals s) i with
        | None => Q.Failure Unsupported = reply
        | Some x => requests all main hidden s budget (results ++ [x]) rest reply
        end
      | Some xs =>
        B.through id (functions (refs m)) i (fun addr =>
          exists result, M.invocation plan all addr xs s budget result /\
            match fst result with
            | Err (fault,_) => Q.Failure fault = reply
            | Ok (t,value) =>
                requests all main hidden t (snd result) (Q.append_result results value) rest reply
            end)
      end) (Q.Failure Unsupported = reply)
  end.

Lemma requests_exact quota limit all main hidden items reply :
  Forall B.unique all -> forall s budget results,
    C.session_ok plan quota limit (all,s,budget) ->
    (requests all main hidden s budget results items reply <->
      Q.requests all main hidden s budget quota results items = reply).
Proof.
  intros labels. induction items as [|[[key args] selector] rest ih]; intros s budget results safe.
  - pose proof (C.total _ _ _ _ (proj1 safe)) as total. unfold E.budget in total.
    cbn [requests Q.requests success].
    now replace (quota - pages_left s) with (E.allocated (memories s)) by lia.
  - cbn [requests]. rewrite R.request,(B.choice _ _ _ _ (B.request _ _ _ _ _ _ labels)).
    destruct (R.lookup_field _ _ _ _ _ _) as [[[id m] i]|]; [|reflexivity].
    destruct args as [xs|].
    + rewrite B.through_exact,(bind_exact _ _ _ (fun a => M.invocation_exact plan _ _ _ _ _ _ a (proj1 safe))).
      destruct (run _ _ _ _ _) as [[[t v]|[fault t]] remaining] eqn:ran; [|reflexivity].
      apply ih. exact (proj1 (C.call _ _ _ _ _ _ _ _ _ _ safe ran)).
    + rewrite get_exact. destruct (Q.read_global _ _ _); [now apply ih|reflexivity].
Qed.

(* Unlike the per-call statement, this derivation passes the very same
   WasmCert store and program to the next request. Read globals from
   that store. The first fault ends the derivation. *)
Fixpoint replay all main hidden root p s w budget results (items : list Q.request) reply :=
  match items with
  | [] => success s budget results (pages (s_mems w)) = reply
  | (key,args,selector) :: rest =>
    B.choose (B.field all (B.target all main hidden selector) key (R.kind args))
      (fun '(id,m,i) =>
      match args with
      | None =>
        match get m (GlobalValues.words w) i with
        | None => Q.Failure Unsupported = reply
        | Some x => replay all main hidden root p s w budget (results ++ [x]) rest reply
        end
      | Some xs =>
        B.through id (functions (refs m)) i (fun addr =>
          exists result u,
            K.observed all s w p plan root addr xs budget result u /\
            match fst result with
            | Err (fault,_) => Q.Failure fault = reply
            | Ok (t,value) =>
                replay all main hidden root p t u (snd result) (Q.append_result results value) rest reply
            end)
      end) (Q.Failure Unsupported = reply)
  end.

Theorem replay_exact quota limit all main hidden root p items reply :
  Forall K.typed all -> Forall Q.supplied items ->
  forall s w budget results,
    C.session_ok plan quota limit (all,s,budget) -> related all s w p ->
    (replay all main hidden root p s w budget results items reply <->
      Q.requests all main hidden s budget quota results items = reply).
Proof.
  intros types words. induction words as [|[[key args] selector] rest valid _ ih];
    intros s w budget results safe ready.
  - pose proof (C.total _ _ _ _ (proj1 safe)) as total. unfold E.budget in total.
    cbn [replay Q.requests success].
    rewrite (page_count _ _ (D.buffers _ _ _ (proj2 (proj2 ready)))).
    now replace (quota - pages_left s) with (E.allocated (memories s)) by lia.
  - cbn [replay]. rewrite R.request,(B.choice _ _ _ _ (B.request _ _ _ _ _ _ (K.names _ types))).
    destruct (R.lookup_field _ _ _ _ _ _) as [[[id m] i]|]; [|reflexivity].
    destruct args as [xs|].
    + rewrite B.through_exact. set (addr := Q.func_addr id (functions (refs m)) i).
      destruct ready as (complete & paired & data).
      split.
      { intros ([[[t v]|[fault t]] remaining] & u & seen & path);
          pose proof (K.replay plan quota _ _ _ _ _ _ _ _ _ _ types complete (proj1 paired) valid (proj1 safe) seen) as ran;
          rewrite ran; [|exact path].
        pose proof (K.preserved plan quota _ _ _ _ _ _ _ _ _ _ paired data (proj1 safe) ran seen) as kept.
        exact (proj1 (ih t u remaining _ (proj1 (C.call _ _ _ _ _ _ _ _ _ _ safe ran)) (conj complete kept)) path). }
      destruct (K.dispatch plan quota all s w p root addr xs budget types complete
        paired data (proj1 safe) valid) as (u & steps & next).
      destruct (run _ _ _ _ _) as [out remaining] eqn:ran.
      intros answer. exists (out,remaining),u. split; [exact steps|].
      assert (related all (E.final_store out) u p) as after by now split.
      destruct out as [[t v]|[fault t]]; [|exact answer].
      apply ih; [exact (proj1 (C.call _ _ _ _ _ _ _ _ _ _ safe ran))|exact after|exact answer].
    + rewrite get_exact,(D.words _ _ _ (proj2 (proj2 ready))).
      destruct (Q.read_global _ _ _); [now apply ih|reflexivity].
Qed.

(* For the public interface one witness suffices. The unrestricted
   model also accepts naturals that have no WasmCert word representation. *)
Definition answers all main hidden s budget items reply :=
  (Forall Q.supplied items /\
    exists root w p, related all s w p /\ replay all main hidden root p s w budget [] items reply) \/
  (~ Forall Q.supplied items /\ requests all main hidden s budget [] items reply).

Lemma supplied_dec items : {Forall Q.supplied items} + {~ Forall Q.supplied items}.
Proof.
  apply Forall_dec. intros [[key [xs|]] target]; [|now left].
  apply Forall_dec. intros n. apply lt_dec.
Qed.

Lemma answers_exact quota limit all main hidden s budget items reply :
  C.session_ok plan quota limit (all,s,budget) -> K.loaded all s ->
  (answers all main hidden s budget items reply <->
   Q.requests all main hidden s budget quota [] items = reply).
Proof.
  intros safe ready. unfold answers.
  pose proof (proj1 (proj2 (proj2 ready))) as types.
  rewrite (requests_exact _ _ _ _ _ _ _ (K.names _ types) _ _ _ safe).
  split.
  - intros [(words & root & w & p & paired & seen)|[_ done]]; [|assumption].
    exact (proj1 (replay_exact _ _ _ _ _ _ _ _ _ types words _ _ _ _ safe paired) seen).
  - intros ran. destruct (supplied_dec items) as [words|bad]; [|now right].
    destruct (K.assemble _ _ ready) as (w & p & paired).
    left. split; [assumption|]. exists (Build_frame [] (Build_instance [] [] [] [] [])),w,p.
    split; [assumption|]. now apply (replay_exact quota limit).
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
            answers next (length all) (R.hidden mode) t remaining items reply
        end
    end.

Theorem batch_exact input mode items limit quota reply :
  Forall C.suitable plan -> C.admissible input ->
  (batch input mode items limit quota reply <-> R.invoke plan input mode items limit quota = reply).
Proof.
  intros good valid. unfold batch,R.invoke.
  assert (C.session_ok plan quota limit ([],Initialization.empty quota,(limit,0))) as initial
    by (split; [apply C.initial|apply C.fresh_fuel]).
  pose proof (K.empty quota) as empty.
  rewrite (bind_exact _ _ _ (fun a =>
    providers_exact _ _ _ good [] [] _ _ a eq_refl eq_refl initial empty)).
  destruct (S.load_providers _ _) as [[[all s] budget]|fault] eqn:loaded; [|reflexivity].
  pose proof (proj1 (C.providers plan quota limit plan good [] [] _ _ _
    (ex_intro _ [] (eq_sym (app_nil_r plan))) eq_refl initial loaded)) as safe.
  pose proof (K.providers plan quota limit plan good [] [] _ _ _
    (ex_intro _ [] (eq_sym (app_nil_r plan))) eq_refl initial empty loaded) as ready.
  rewrite (bind_exact _ _ _ (fun a => instantiate_exact _ _ _ _ _ _ _ a (proj1 safe) ready valid)).
  destruct (S.instantiate _ _ _ _ _ _) as [[[next t] remaining]|fault] eqn:made; [|reflexivity].
  apply (answers_exact quota limit).
  - exact (proj1 (C.instantiate _ _ _ _ _ _ _ _ _ _ safe valid made)).
  - exact (K.started _ _ _ _ _ _ _ _ _ _ safe ready valid made).
Qed.
End Execution.

(* A successful numeric reply contains at most one word per request.
   Recover each word from the WasmCert value that produced it, including
   globals read after earlier calls. *)
Lemma call_value plan all s w p root addr args budget t x left u :
  K.observed all s w p plan root addr args budget (Ok (t,Some x),left) u ->
  exists v, GlobalValues.word v = x.
Proof.
  intros [[_ [bad _]]|(m & a & vs & outputs & _ & _ & _ & seen)]; [discriminate|].
  destruct (MixedCalls.path_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ seen) as
    [(g & stack & t0 & cfg & bad & _)|([values|] & final & returned & _)]; try discriminate.
  cbn [fst FrameExecution.returned ControlTargets.words] in returned.
  injection returned as _ hit. symmetry in hit.
  change (nth_error (rev (map GlobalValues.word values)) 0 = Some x) in hit.
  apply nth_error_In in hit.
  apply (proj2 (in_rev _ _)) in hit. apply in_map_iff in hit as (v & eq & _). now exists v.
Qed.

Definition numeric (items : list Q.request) results :=
  exists vs, results = map GlobalValues.word vs /\ length vs <= length items.

Lemma replay_values plan all main hidden root p items values steps pages :
  forall s w budget prev,
    replay plan all main hidden root p s w budget (map GlobalValues.word prev) items
      (Q.Success (Q.Numbers values,steps,pages)) ->
    exists vs, values = map GlobalValues.word vs /\ length vs <= length prev + length items.
Proof.
  induction items as [|[[key args] selector] rest ih]; intros s w budget prev path.
  - cbn [replay] in path. unfold success in path. destruct (output s) as [[cap data]|]; [discriminate|].
    injection path as <- _ _. exists prev. split; [reflexivity|cbn [length]; lia].
  - cbn [replay] in path. destruct path as [([[id m] i] & found & path)|[_ bad]]; [|discriminate].
    cbn [length]. destruct args as [xs|].
    + destruct path as (addr & _ & [[[t [x|]]|[fault t]] left] & u & seen & path);
        cbn [fst snd Q.append_result] in path; try discriminate.
      * destruct (call_value plan _ _ _ _ _ _ _ _ _ _ _ _ seen) as [v <-].
        replace (map GlobalValues.word prev ++ [GlobalValues.word v])
          with (map GlobalValues.word (prev ++ [v])) in path by now rewrite map_app.
        destruct (ih _ _ _ _ path) as (vs & eq & count). exists vs. split; [assumption|].
        rewrite app_length in count. cbn [length] in count. lia.
      * destruct (ih _ _ _ _ path) as (vs & eq & count). exists vs. split; [assumption|lia].
    + unfold get,GlobalValues.words in path.
      destruct (nth_error _ _) as [ref|]; [|discriminate].
      rewrite nth_error_map in path. destruct (nth_error _ _) as [g|]; [|discriminate].
      cbn [option_map] in path.
      replace (map GlobalValues.word prev ++ [GlobalValues.word (g_val g)])
        with (map GlobalValues.word (prev ++ [g_val g])) in path by now rewrite map_app.
      destruct (ih _ _ _ _ path) as (vs & eq & count). exists vs. split; [assumption|].
      rewrite app_length in count. cbn [length] in count. lia.
Qed.

Theorem results plan input mode items limit quota values steps pages :
  Forall Q.supplied items ->
  batch plan input mode items limit quota (Q.Success (Q.Numbers values,steps,pages)) ->
  numeric items values.
Proof.
  intros valid [[[[all s] budget]|] [_ path]]; [|discriminate].
  destruct path as [[[[next t] remaining]|] [_ path]]; [|discriminate].
  destruct path as [(_ & root & w & p & _ & seen)|[bad _]]; [|contradiction].
  exact (replay_values plan next _ _ root p items values steps pages t w remaining [] seen).
Qed.
