(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia.
From Wasm Require Import datatypes operations instantiation_func interpreter_func.
From Proof Require Import IndexDecoding FunctionBridge BodyStream ContextDecoding HostExecution
  MeteredCalls EntryExecution CallExecution LinkedExecution.
From Proof Require LinkedAllocation LinkedMetadata RuntimeImports Initialization StateAccess
  StoreEffects LinkedBindings CallSequence.
Import ListNotations interpreter_func.EmptyHost.
Module I := Initialization.
Module P := LinkedAllocation.
Module M := LinkedMetadata.
Module B := RuntimeImports.
Module D := LinkedBindings.
Local Opaque Nat.pow Nat.div Nat.modulo.

(* The invariants for the next link mention only the current stores,
   installed code and public names. There is no assumption about the
   calls a guest will make or the number of steps it will run. *)
Record world providers bases w env s history all p objects : Prop := {
  code : library bases providers w env (StateAccess.view s history) all p objects;
  names : B.directory env all;
  exported : B.published w history env all;
  budgets : M.capacities s w;
  channel : output s = None;
  tables : P.aligned p (length all) (entries s) history;
  links : Forall (fun obj => M.linked obj w history s) objects
}.

Lemma empty quota :
  world [] [] empty_store_record [] (I.empty quota) [] [] empty_program [].
Proof.
  constructor.
  - exact empty_library.
  - split; [constructor|reflexivity].
  - intros scope bad. contradiction.
  - constructor.
  - reflexivity.
  - constructor; [constructor|constructor|reflexivity].
  - constructor.
Qed.

Lemma data providers bases w env s history all p objects :
  world providers bases w env s history all p objects ->
  Forall (connected s w p) objects.
Proof.
  intros [lib _ _ _ _ aligned bindings]. apply Forall_forall. intros obj member.
  destruct (proj1 (Forall_forall _ _) bindings _ member) as [resources table].
  split; [exact resources|].
  exact (P.connect _ _ _ _ _ _ _ _ (stores _ _ _ _ _ _ _ _ lib) aligned
    (projection _ _ _ _ _ _ _ _ lib) table).
Qed.

Lemma ready providers bases w env s history all p objects :
  world providers bases w env s history all p objects ->
  CallSequence.runnable all p true s w.
Proof.
  intros state. pose proof (data _ _ _ _ _ _ _ _ _ state) as linked.
  destruct state as [lib _ _ caps out _ _]. split.
  - exact (close _ _ _ _ _ (definitions _ _ _ _ _ _ _ _ lib) linked).
  - exact (M.initial _ _ _ _ (stores _ _ _ _ _ _ _ _ lib) caps out).
Qed.

(* A later import can observe a memory's new size and a global's new
   value. It still resolves the same addresses, limits and signatures. *)
Lemma after_call providers bases w env s history all p objects t u :
  world providers bases w env s history all p objects ->
  coupled all s w p true t u ->
  world providers bases u env t history all p objects.
Proof.
  intros [[lengths registry stores visible index compiled] dir pub caps out aligned bindings] paired.
  pose proof (fixed_layout _ _ _ _ _ _ _ paired) as stable.
  assert (s_funcs u = s_funcs w) as funcs by exact (f_equal MemoryExecution.functions_of stable).
  assert (s_tables u = s_tables w) as tabs by exact (f_equal MemoryExecution.tables_of stable).
  assert (M.memory_limits u = M.memory_limits w) as limits by
    exact (f_equal MemoryExecution.memory_limits stable).
  destruct (matching _ _ _ _ _ _ _ paired eq_refl) as [[safe _] (bs & hs & words & images & _)].
  assert (L.agrees bases (StateAccess.view t history) u) as agree.
  { split; [exact words|]. split; [exact images|].
    unfold GlobalValues.tables. rewrite tabs. exact (proj2 (proj2 stores)). }
  assert (M.grows w history s u history t) as grew.
  { assert (M.declared u = M.declared w) as decl by exact (f_equal MemoryExecution.declarations stable).
    constructor; unfold M.table_limits; rewrite ?decl,?limits,?tabs,?(StoreEffects.ceilings _ _ safe);
      now intros k x hit. }
  constructor.
  - constructor; try assumption.
    + unfold indexed. now rewrite funcs.
    + unfold assembled. now rewrite funcs.
  - exact dir.
  - exact (M.published _ _ _ _ _ _ _ grew agree _ _ pub).
  - unfold M.capacities. rewrite limits.
    exact (M.resized _ _ _ (StoreEffects.sound _ _ safe) (StoreEffects.ceilings _ _ safe) caps).
  - now rewrite (fixed_output _ _ _ _ _ _ _ paired).
  - now rewrite (fixed_entries _ _ _ _ _ _ _ paired).
  - apply Forall_forall. intros obj member.
    exact (M.preserve _ _ _ _ _ _ _ grew agree _ (proj1 (Forall_forall _ _) bindings _ member)).
Qed.

Lemma dispatch providers bases w env s history all p objects root m addr a args results budget out next :
  world providers bases w env s history all p objects ->
  nth_error all (fst addr) = Some m ->
  p addr a (Tf (map typeof args) results) ->
  run all addr (map GlobalValues.word args) s budget = (out,next) ->
  exists u, CallSequence.observed all p true s w root m addr a args results budget out next u /\
    world providers bases u env (StoreEffects.final_store out) history all p objects /\
    StoreEffects.budget (StoreEffects.final_store out) = StoreEffects.budget s.
Proof.
  intros state found provided ran.
  destruct (CallSequence.dispatch all p true s w root m addr a args results budget out next
    (ready _ _ _ _ _ _ _ _ _ state) found provided ran) as (u & observed & _).
  pose proof (CallSequence.end_stores _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ observed) as paired.
  exists u. split; [exact observed|]. split.
  - exact (after_call _ _ _ _ _ _ _ _ _ _ _ state paired).
  - exact (CallSequence.pages _ _ _ _ _ _ paired).
Qed.

Lemma register providers bases w env s history all p objects input r wasm vs u owner exports start
    next b out t pages :
  world providers bases w env s history all p objects ->
  let d := L.input r in
  let id := length all in
  binary input d wasm ->
  E.bind env d (ModuleContext.linked (L.source d)) = Some r ->
  L.imports_at bases r vs -> B.bound w history r b ->
  interp_instantiate w wasm vs = Some (u,owner,exports,start) ->
  L.agrees (bases ++ [length (s_funcs w)]) next u ->
  P.allocation id r b s history next out t ->
  P.aligned (extend_code p id w wasm) (S id) (entries t) (L.histories next) ->
  let m := D.instance_at r out in
  start_entry (extend_code p id w wasm) id (functions out) (L.sections d) /\
  exists new_objects,
    world (providers ++ [R.Provider (L.name d) exports]) (bases ++ [length (s_funcs w)]) u
      (env ++ [E.register id r (StateAccess.view s history)])
      (P.reserved t pages) (L.histories next) (all ++ [m])
      (extend_code p id w wasm) new_objects.
Proof.
  intros [lib directory published caps channel aligned bindings] d id encoded bound imported
    resolved ran after allocated tables m.
  pose proof (lengths _ _ _ _ _ _ _ _ lib) as size.
  pose proof (proj1 (registry _ _ _ _ _ _ _ _ lib)) as count.
  destruct (extend (fun _ => out) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lib encoded
    bound eq_refl imported ran after) as (ins & typed & library' & startup & _).
  split.
  { unfold id. now rewrite size,(P.code_refs _ _ _ _ _ _ _ _ allocated). }
  assert (body : module_at (fun _ => out) (length env) r = m).
  { unfold module_at,m,D.instance_at,attach.
    rewrite <- (P.code_refs _ _ _ _ _ _ _ _ allocated). now destruct out. }
  cbn zeta in library'. rewrite body in library'.
  assert (at_base : P.allocation (length bases) r b s history next out t).
  { now rewrite <- count,<- size. }
  destruct (D.resources _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pages (stores _ _ _ _ _ _ _ _ lib)
    caps encoded typed bound imported resolved ran at_base after)
    as (grew & capacities & slots & last).
  pose proof (P.view _ _ _ _ _ _ _ _ allocated) as image.
  assert (final : StateAccess.view (P.reserved t pages) (L.histories next) = next) by exact image.
  assert (paired : L.agrees (bases ++ [length (s_funcs w)])
    (StateAccess.view (P.reserved t pages) (L.histories next)) u) by now rewrite final.
  exists (objects ++ [interface_at m owner wasm ins]). constructor.
  - unfold id. now rewrite final,size.
  - unfold id. rewrite size.
    exact (B.register _ _ _ r input wasm out directory encoded
      (P.code_refs _ _ _ _ _ _ _ _ allocated)).
  - intros scope member obj found. apply in_app_iff in member as [old|[same|bad]]; [| |contradiction].
    + exact (M.published_after _ _ _ _ _ _ _ grew paired _ _ m directory published _ old _ found).
    + subst scope. cbn [E.register E.id] in found.
      rewrite lookup,nth_error_app2,Nat.sub_diag in found by (unfold id; lia).
      injection found as <-. unfold id. rewrite size,count. exact slots.
  - exact capacities.
  - exact (eq_trans (P.channel _ _ _ _ _ _ _ _ allocated) channel).
  - rewrite app_length. cbn [length]. rewrite Nat.add_1_r. exact tables.
  - apply Forall_app. split; [|constructor; [exact last|constructor]].
    apply Forall_forall. intros obj member.
    exact (M.preserve _ _ _ _ _ _ _ grew paired _ (proj1 (Forall_forall _ _) bindings _ member)).
Qed.

Definition cost d := I.pages (ModuleContext.memory (L.source d)).
Fixpoint reservation ds :=
  match ds with [] => 0 | d :: tail => cost d + reservation tail end.

Definition entry_point (p : program) id out d start :=
  match ModuleValidation.startup (L.sections d),start with
  | None,None => True
  | Some i,Some a => p (Requests.func_addr id (functions out) i) a (Tf [] [])
  | _,_ => False
  end.

(* Select a start in the combined index space. Its defining module may
   be any earlier provider, including a target reached by re-export. *)
Lemma prepare providers bases w env s history all p objects input d wasm vs u owner exports start :
  world providers bases w env s history all p objects ->
  binary input d wasm ->
  R.addresses providers (ModuleContext.linked (L.source d)) = Some vs ->
  interp_instantiate w wasm vs = Some (u,owner,exports,start) ->
  (ModuleValidation.startup (L.sections d) = None <-> start = None) /\
  exists b, B.imports all s d = Some b /\
    if Nat.ltb (pages_left s) (cost d) then B.install all s d = None
    else exists env' t history' out q objects',
      let all' := all ++ [guest (L.name d) (L.source d) (L.sections d) out] in
      B.install all s d = Some (all',t) /\
      pages_left t = pages_left s - cost d /\ StoreEffects.budget t = StoreEffects.budget s /\
      world (providers ++ [R.Provider (L.name d) exports]) (bases ++ [length (s_funcs w)])
        u env' t history' all' q objects' /\
      entry_point q (length all) out d start.
Proof.
  intros state encoded names ran.
  pose proof (proj1 (ready _ _ _ _ _ _ _ _ _ state)) as closed.
  destruct (P.from_bytes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (code _ _ _ _ _ _ _ _ _ state) (LinkedPrograms.names _ _ _ _ _ _ _ _ _ state)
    (exported _ _ _ _ _ _ _ _ _ state) closed (tables _ _ _ _ _ _ _ _ _ state) encoded names ran)
    as (r & after & b & bound & same & imported & resolved & binding & _ & paired & selected & _ & result).
  subst d. unfold E.start_target in selected. split.
  { destruct (ModuleValidation.startup _),start; try contradiction; split; congruence. }
  exists b. split; [assumption|]. unfold cost. cbn zeta in result.
  destruct (Nat.ltb _ _); [exact result|].
  destruct result as (out & t & allocated & installed & budget & view & channel & aligned).
  destruct (register _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (pages_left s - cost (L.input r))
    state encoded bound imported binding ran paired allocated aligned) as [typed [new loaded]].
  eexists. eexists. eexists. exists out. eexists. exists new.
  split; [exact installed|]. split; [reflexivity|]. split; [exact budget|]. split; [exact loaded|].
  unfold entry_point. destruct (ModuleValidation.startup _) as [i|] eqn:chosen, start as [a|];
    try contradiction; [|exact I].
  destruct (typed i chosen) as [k provided].
  rewrite B.redirect. pose proof (proj1 (projection _ _ _ _ _ _ _ _
    (code _ _ _ _ _ _ _ _ _ loaded) _ _ _ provided)) as address.
  rewrite (P.code_refs _ _ _ _ _ _ _ _ allocated) in address.
  cbn [option_map StoreViews.target] in selected. now rewrite selected in address; injection address as ->.
Qed.

(* The reference does not meter pages. Under successful reference links,
   the first reservation that cannot be paid is the only reason for this
   no-start chain to stop before installing the remaining modules. *)
Theorem replay providers bases w ds modules final end_bases u :
  E.links providers bases w ds modules final end_bases u ->
  forall inputs env s history all p objects,
    encodings inputs ds modules ->
    world providers bases w env s history all p objects ->
    if Nat.ltb (pages_left s) (reservation ds) then B.link all s ds = None
    else exists env' t history' all' q objects',
      B.link all s ds = Some (all',t) /\
      pages_left t = pages_left s - reservation ds /\ StoreEffects.budget t = StoreEffects.budget s /\
      world final end_bases u env' t history' all' q objects'.
Proof.
  intros chain. induction chain as
    [providers bases w|providers bases w d wasm vs mid owner exports ds modules final end_bases u
      addresses loaded more ih]; intros inputs env s history all p objects encoded state.
  - cbn [reservation]. rewrite (proj2 (Nat.ltb_ge _ 0) (Nat.le_0_l _)).
    exists env,s,history,all,p,objects. now rewrite Nat.sub_0_r.
  - inversion encoded as [|input decl module' tail ds' modules' first rest]; subst.
    destruct (prepare _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ state first addresses loaded)
      as [none (b & _ & step)].
    pose proof (proj2 none eq_refl) as absent.
    cbn [B.link reservation]. rewrite absent.
    destruct (Nat.ltb (pages_left s) (cost d)) eqn:enough.
    + rewrite step. apply Nat.ltb_lt in enough.
      now rewrite (proj2 (Nat.ltb_lt _ _) (Nat.lt_le_trans _ _ _ enough (Nat.le_add_r _ _))).
    + apply Nat.ltb_ge in enough.
      destruct step as (env' & t & hs & out & q & objs & built & left & budget & later & _).
      rewrite built. specialize (ih _ _ _ _ _ _ _ rest later).
      assert (Nat.ltb (pages_left s) (cost d + reservation ds) =
          Nat.ltb (pages_left t) (reservation ds)) as same.
      { apply Bool.eq_true_iff_eq. rewrite !Nat.ltb_lt. lia. }
      rewrite same. destruct (Nat.ltb _ _); [exact ih|].
      destruct ih as (env'' & v & hs' & all'' & p' & objs' & linked & amount & charge & done).
      exists env'',v,hs',all'',p',objs'. split; [assumption|]. split; [lia|].
      split; [congruence|exact done].
Qed.

Lemma public providers bases w env s history all p objects :
  world providers bases w env s history all p objects ->
  B.public providers all s w p.
Proof.
  intros state name key a chosen.
  destruct (public_execution _ _ _ _ _ _ _ _ _ (code _ _ _ _ _ _ _ _ _ state)
    (proj2 (ready _ _ _ _ _ _ _ _ _ state)) (data _ _ _ _ _ _ _ _ _ state) _ _ _ chosen)
    as (scope & i & m & cl & stored & field & here & provided & execution).
  exists (B.target (scope,i)),m,cl. split.
  - now rewrite (B.selection _ _ _ _ 0 (names _ _ _ _ _ _ _ _ _ state)),field.
  - exact (conj stored (conj here (conj provided execution))).
Qed.

Theorem from_bytes inputs ds :
  Forall2 (L.decoded_request UnicodeNames.utf8) inputs ds ->
  exists modules, encodings inputs ds modules /\
    forall providers bases w,
      E.links [] [] empty_store_record ds modules providers bases w ->
      forall quota, if Nat.ltb quota (reservation ds) then B.link [] (I.empty quota) ds = None
      else exists env s history all p objects,
        B.link [] (I.empty quota) ds = Some (all,s) /\
        pages_left s = quota - reservation ds /\ StoreEffects.budget s = quota /\
        world providers bases w env s history all p objects /\
        CallSequence.runnable all p true s w /\ B.public providers all s w p.
Proof.
  intros decoded. destruct (choose_all _ _ decoded) as [modules pairs].
  exists modules. split; [assumption|]. intros providers bases w linked quota.
  pose proof (replay _ _ _ _ _ _ _ _ linked _ _ _ _ _ _ _ pairs (empty quota)) as done.
  cbn [pages_left I.empty] in done. destruct (Nat.ltb _ _); [exact done|].
  destruct done as (env & s & history & all & p & objects & got & remaining & budget & state).
  exists env,s,history,all,p,objects. split; [exact got|]. split; [exact remaining|].
  split; [exact budget|]. split; [exact state|].
  exact (conj (ready _ _ _ _ _ _ _ _ _ state) (public _ _ _ _ _ _ _ _ _ state)).
Qed.

Print Assumptions from_bytes.
