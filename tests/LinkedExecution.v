(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia.
From Wasm Require Import datatypes operations instantiation_spec instantiation_func interpreter_func.
From Wasm Require interp_instantiate_sound.
From Proof Require Import IndexDecoding FunctionBridge BodyStream ContextDecoding HostExecution
  MeteredCalls EntryExecution CallExecution ModuleExecution.
From Proof Require Initialization LinkedExports LinkedStores ImportResolution MemoryExecution.
Import ListNotations interpreter_func.EmptyHost.
Module E := LinkedExports.
Module L := LinkedStores.
Module R := ImportResolution.
Module F := ImportResolution.FunctionAddresses.

(* The flattened address alone does not establish that a local index
   belongs to a module. Every exported reference, including a re-export,
   must already name a definition of this program. *)
Definition visible (p : program) env :=
  forall scope, In scope env -> forall key i,
    R.field (R.provider_exports (E.public scope)) key 0 = Some i ->
    exists a tf, p (F.address (E.id scope) (E.refs scope) i) a tf.

Lemma resolve env p d items r :
  visible p env -> E.bind env d items = Some r ->
  Forall (fun addr => exists a tf, p addr a tf) (L.functions r).
Proof.
  intros registered. revert r.
  induction items as [|[[name key] desc] items ih]; intros r.
  - intros [= <-]. constructor.
  - cbn [E.bind E.find_field].
    destruct (List.find _ env) as [scope|] eqn:provider; [|discriminate].
    destruct (R.field _ _ _) as [i|] eqn:field; [|discriminate].
    destruct (E.bind _ _ _) as [rest|] eqn:more; [|discriminate].
    intros [= <-]. specialize (ih rest eq_refl).
    destruct desc; try exact ih. constructor; [|exact ih].
    apply find_some in provider as [found _]. exact (registered scope found key i field).
Qed.

Definition indexed bases (w : store_record) (p : program) :=
  forall addr a tf, p addr a tf ->
    F.project bases addr = Some a /\
    exists cl, nth_error (s_funcs w) a = Some cl /\ cl_type cl = tf.

Definition external (w : store_record) (index : funcidx) tf :=
  let 'Mk_funcidx a := index in
  exists cl, nth_error (s_funcs w) a = Some cl /\ cl_type cl = tf.

Lemma functions_checked w vs ins :
  seq.all2 (external_type_checker w) vs ins = true ->
  Forall2 (external w) (ext_funcs vs) (ext_t_funcs ins).
Proof.
  revert ins. induction vs as [|[ [i]|[i]|[i]|[i]] vs ih];
    intros [|[tf|t|mem|g] ins] checked; try discriminate; try constructor.
  all: apply Bool.andb_true_iff in checked as [head tail]; try discriminate; try exact (ih _ tail).
  apply Bool.andb_true_iff in head as [_ entry].
  destruct (nth_error (s_funcs w) i) as [cl|] eqn:found; [|discriminate].
  exists cl. split; [exact found|]. symmetry. now apply (ssrbool.elimT eqtype.eqP).
Qed.

Definition imported (p : program) refs vs ins :=
  length refs = length (ext_t_funcs ins) /\
  length (ext_funcs vs) = length (ext_t_funcs ins) /\
  forall j tf, nth_error (ext_t_funcs ins) j = Some tf ->
    exists ref a, nth_error refs j = Some ref /\
      nth_error (ext_funcs vs) j = Some (Mk_funcidx a) /\ p ref a tf.

Lemma checked_imports bases w p refs vs ins :
  indexed bases w p ->
  Forall (fun addr => exists a tf, p addr a tf) refs ->
  F.imports_at bases refs vs ->
  seq.all2 (external_type_checker w) vs ins = true ->
  imported p refs vs ins.
Proof.
  intros index known mapped checked.
  pose proof (functions_checked _ _ _ checked) as types.
  pose proof (ModuleValidation.paired_length _ _ _ types) as size.
  split; [now rewrite (ModuleValidation.paired_length _ _ _ mapped)|].
  split; [exact size|]. intros j tf lookup.
  destruct (paired_right _ _ _ _ _ types lookup) as ([a] & found & cl & stored & actual).
  destruct (paired_right _ _ _ _ _ mapped found) as (ref & hit & address).
  apply Forall_forall with (x:=ref) in known; [|exact (nth_error_In _ _ hit)].
  destruct known as (other & sig & provided).
  destruct (index _ _ _ provided) as (flat & value & at_other & correct).
  rewrite flat in address. injection address as ->. rewrite stored in at_other. injection at_other as <-.
  exists ref,a. now rewrite <- actual,correct.
Qed.

Definition grow (p : program) index base fts : program :=
  fun addr a tf => p addr a tf \/ local_program index base fts addr a tf.

Definition direct (p : program) index refs owner types :=
  forall j tf, nth_error types j = Some tf ->
    exists a, nth_error (inst_funcs owner) j = Some a /\ p (F.address index refs j) a tf.

Lemma resolve_indices p index base refs vs ins owner fts n :
  imported p refs vs ins ->
  inst_funcs owner = addresses vs base n ->
  length fts = n ->
  direct (grow p index base fts) index refs owner (ext_t_funcs ins ++ fts).
Proof.
  intros [size [count imports]] slots <- j tf hit.
  unfold addresses in slots. rewrite slots. unfold F.address,F.get_or.
  destruct (lt_dec j (length (ext_t_funcs ins))) as [early|local].
  - rewrite nth_error_app1 in hit by assumption.
    destruct (imports _ _ hit) as (ref & a & found & external & known).
    exists a. rewrite nth_error_app1 by (rewrite map_length; lia).
    rewrite nth_error_map,external,(nth_error_nth _ _ _ found). split; [reflexivity|now left].
  - rewrite nth_error_app2 in hit by lia.
    rewrite nth_error_app2 by (rewrite map_length; lia).
    rewrite nth_overflow by lia. rewrite map_length,count,size.
    exists (base + (j-length (ext_t_funcs ins))).
    split; [apply IP.gen_index_lookup; apply nth_error_Some; congruence|].
    right. unfold local_program. now cbn [fst snd].
Qed.

Definition extends (old new : program) :=
  forall addr a tf, old addr a tf -> new addr a tf.
Lemma retained (p : program) index base fts : extends p (grow p index base fts).
Proof. intros addr a tf prior. now left. Qed.

Lemma extend_indexed bases (w u : store_record) p owner m fs fts C :
  indexed bases w p ->
  inst_types owner = tc_types_t C ->
  functions_at m C fs fts ->
  s_funcs u = s_funcs w ++ map (fun fn => IP.gen_func_instance host_function_eqType fn owner) fs ->
  indexed (bases ++ [length (s_funcs w)]) u
    (grow p (length bases) (length (s_funcs w)) fts).
Proof.
  intros index types entries new [mid i] a [ps rs] [prior|[same [flat hit]]].
  - destruct (index _ _ _ prior) as (address & cl & stored & actual).
    split; [now apply F.retained|]. exists cl. split; [|exact actual].
    rewrite new,nth_error_app1; [assumption|apply nth_error_Some; congruence].
  - cbn [fst snd] in *. subst mid a.
    destruct (entries _ _ _ hit) as (id & groups & tree & body & code & _ & _ & _ & typed).
    split.
    + unfold F.project. cbn [fst snd]. now rewrite nth_error_app2,Nat.sub_diag by lia.
    + pose proof (stored_slice _ _ _ _ new _ _ code) as found.
      rewrite (native _ _ _ _ _ _ types typed) in found.
      eexists. split; [exact found|reflexivity].
Qed.

(* The environment can contain unrelated modules. The obligations here
   concern only the initial data bindings of participating instances.
   There are no assumptions about control flow or execution traces. *)
Record interface := Interface {
  guest_instance : instance;
  owner : datatypes.instance;
  global_types : list global_type;
  memory_types : list memory_type
}.

Definition connected s w (p : program) obj :=
  let m := guest_instance obj in
  let inst := owner obj in
  resources s w m inst (global_types obj) (memory_types obj) /\
  forall c, let k := Wasm_int.nat_of_uint i32m c in
    let element := CallDispatch.element (MemoryExecution.layout w) (Build_frame [] inst) c in
    match table_entry s m k with
    | None => element = None
    | Some addr => exists a tf, element = Some a /\ p addr a tf
    end.

Definition assembled all (w : store_record) (p : program) objects :=
  forall later s u more q, s_funcs u = s_funcs w ++ more ->
    extends p q -> Forall (connected s u q) objects ->
    forall addr a tf, p addr a tf -> installed (all ++ later) s u q true true addr a tf.

Lemma close all w p objects s :
  assembled all w p objects -> Forall (connected s w p) objects ->
  closed all s w p true true.
Proof.
  intros code data.
  pose proof (code [] s w [] p (eq_sym (app_nil_r _)) (fun _ _ _ h => h) data) as done.
  now rewrite app_nil_r in done.
Qed.

Lemma append all w p objects m u owner C fs fts :
  assembled all w p objects ->
  functions_at m C fs fts ->
  types m = map TypingBridge.Indexed.tags_of (tc_types_t C) ->
  inst_types owner = tc_types_t C ->
  s_funcs u = s_funcs w ++ map (fun fn => IP.gen_func_instance host_function_eqType fn owner) fs ->
  let next := grow p (length all) (length (s_funcs w)) fts in
  direct next (length all) (functions (refs m)) owner (tc_func_t C) ->
  assembled (all ++ [m]) u next
    (objects ++ [Interface m owner (tc_global C) (tc_memory C)]).
Proof.
  intros before entries types_ok sigs created next calls later s v more q stored bigger bindings.
  apply Forall_app in bindings as [prior last].
  inversion last as [|? ? [resources slots] _]; subst.
  intros addr a tf [old|new].
  - rewrite <- app_assoc.
    eapply (before ([m] ++ later) s v
      (map (fun fn => IP.gen_func_instance host_function_eqType fn owner) fs ++ more) q);
      [now rewrite stored,created,app_assoc| |exact prior|exact old].
    intros ref j ty hit. apply bigger. now left.
  - refine (definition_slice _ m s v (length all) fs fts C owner (length (s_funcs w)) true true q
      _ entries I _ _ addr a tf new).
    + rewrite <- app_assoc,nth_error_app2,Nat.sub_diag by lia. reflexivity.
    + intros i fn found.
      pose proof (stored_slice _ _ _ _ created _ _ found) as hit.
      rewrite stored,nth_error_app1; [exact hit|].
      rewrite created,app_length,map_length. apply Nat.add_lt_mono_l. apply nth_error_Some. congruence.
    + split; [intros _; exact resources|]. split; [|exact (conj sigs (conj types_ok slots))].
      intros j ty hit. destruct (calls _ _ hit) as (n & at_j & known).
      exists n. split; [exact at_j|now apply bigger].
Qed.

Lemma valid_exports wasm ins outs key i :
  module_typing wasm ins outs ->
  R.field (map R.expose (mod_exports wasm)) key 0 = Some i ->
  i < length (ext_t_funcs ins) + length (mod_funcs wasm).
Proof.
  intros typed found.
  pose proof (R.field_lookup (mod_exports wasm) key (Func 0)) as eq.
  cbn [R.kind] in eq. rewrite found in eq.
  destruct (List.find _ _) as [[name desc]|] eqn:lookup; [|discriminate].
  injection eq as <-. apply find_some in lookup as [member _].
  destruct wasm. cbn [module_typing] in typed.
  destruct typed as (fts & gts & functions & _ & _ & _ & _ & _ & _ & _ & exports).
  cbn [datatypes.mod_funcs]. rewrite (ModuleValidation.paired_length _ _ _ functions).
  clear -member exports. cbn [datatypes.mod_exports] in member.
  induction exports as [|exp ty fields ts first more ih]; [contradiction|].
  destruct member as [->|later]; [|now apply ih].
  destruct ty; try discriminate. apply Bool.andb_true_iff in first as [bound _].
  apply (ssrbool.elimT ssrnat.ltP) in bound. cbn [tc_func_t] in bound.
  now rewrite app_length in bound.
Qed.

Lemma publish env st r wasm (p q : program) owner ins outs fts :
  visible p env -> extends p q ->
  mod_exports wasm = map ModuleValidation.export_of (ModuleValidation.labels (L.sections (L.input r))) ->
  length (mod_funcs wasm) = length fts ->
  module_typing wasm ins outs ->
  direct q (length env) (L.functions r) owner (ext_t_funcs ins ++ fts) ->
  visible q (env ++ [E.register (length env) r st]).
Proof.
  intros prior bigger exports count typed calls scope member key i hit.
  apply in_app_iff in member as [old|[same|bad]]; [| |contradiction].
  - destruct (prior _ old _ _ hit) as (a & tf & known).
    exists a,tf. now apply bigger.
  - subst scope. pose proof (valid_exports _ _ _ key i typed ltac:(rewrite exports; exact hit)) as valid.
    rewrite count,<- app_length in valid. apply nth_error_Some in valid.
    destruct (nth_error _ _) as [tf|] eqn:at_i; [|contradiction].
    destruct (calls _ _ at_i) as (a & _ & provides). now exists a,tf.
Qed.

(* Pick all function, global and segment witnesses before seeing the
   provider store. Linking uses exactly those decoded modules. *)
Definition binary input d wasm :=
  let source := L.source d in let extra := L.sections d in
  L.corresponding d wasm /\
  exists tfs fs gs es ds fts defs ins outs,
    representation input source extra tfs fs gs es ds fts defs ins /\
    wasm = ModuleValidation.build source tfs fs gs es ds extra /\
    ModuleValidation.checked wasm
      (seq.all (FunctionBridge.validate tfs fs gs (ModuleValidation.imported source)
        (ModuleValidation.tabs source) (ModuleValidation.mems source) fts) defs) ins outs.

Lemma choose input d :
  L.decoded_request UnicodeNames.utf8 input d -> exists wasm, binary input d wasm.
Proof.
  intros hit.
  destruct (ModuleValidation.module_validation _ _ _ _ hit)
    as (tfs & fs & gs & fts & defs & ins & es & ds & outs & sigs & decl & types & imports &
        bodies & paired & glob & elem & dat & _ & layout & checked).
  exists (ModuleValidation.build (L.source d) tfs fs gs es ds (L.sections d)). split.
  - split; [exact (L.decoded_limits _ _ _ _ hit)|].
    exists tfs,fs,gs,fts,defs,ins,es,ds,outs.
    repeat (split; [assumption || reflexivity|]). exact checked.
  - exists tfs,fs,gs,es,ds,fts,defs,ins,outs. split; [|now split].
    constructor; [|assumption..].
    exact (ModuleEncoding.recover_layout _ _ _ _ _ _ _ _ _ sigs decl types imports bodies layout).
Qed.

Lemma checked_types (w u : store_record) wasm vs owner exports start valid ins outs :
  ModuleValidation.checked wasm valid ins outs ->
  interp_instantiate w wasm vs = Some (u,owner,exports,start) ->
  module_typing wasm ins outs /\ seq.all2 (external_type_checker w) vs ins = true.
Proof.
  intros [check sound]. unfold interp_instantiate. rewrite check. destruct valid; [|discriminate].
  destruct (seq.all2 _ _ _); [intros _; now split; [apply sound|]|discriminate].
Qed.

Definition attach (supply : nat -> bindings) id (r : L.request) :=
  let prior := supply id in
  bind (L.functions r) (global_refs prior) (table prior) (memory prior).

Definition module_at supply id (r : L.request) :=
  let d := L.input r in
  guest (L.name d) (L.source d) (L.sections d) (attach supply id r).

(* Reuse the named-field resolver. The callback supplies only the data
   bindings. The function references are always computed by bind. *)
Fixpoint load supply env st all ds :=
  match ds with
  | [] => Some (env,st,all)
  | d :: rest =>
    match E.bind env d (ModuleContext.linked (L.source d)) with
    | None => None
    | Some r =>
      let id := length env in
      match E.start_target id r,L.load id r st with
      | None,Some next => load supply (env ++ [E.register id r st]) next
          (all ++ [module_at supply id r]) rest
      | _,_ => None
      end
    end
  end.

Record library bases providers w env st all p objects : Prop := Library {
  lengths : length all = length env;
  registry : E.registry bases env providers;
  stores : L.agrees bases st w;
  exposed : visible p env;
  projection : indexed bases w p;
  definitions : assembled all w p objects
}.

Definition function_import item :=
  match snd (item : item_type) with Func _ => True | _ => False end.

Definition functions_alone d :=
  let source := L.source d in
  Forall function_import (ModuleContext.linked source) /\
  ModuleContext.variables source = [] /\
  ModuleContext.table source = None /\ ModuleContext.memory source = None.

Definition independent obj :=
  global_types obj = [] /\ memory_types obj = [] /\
  inst_tab (owner obj) = [] /\ table (refs (guest_instance obj)) = None.

Lemma unbound obj :
  independent obj -> forall s w p, connected s w p obj.
Proof.
  intros (globals & memories & address & absent) s w p. unfold connected.
  split.
  - unfold resources,StateExecution.links. rewrite globals,memories.
    split; [intros [|j] g bad; discriminate|contradiction].
  - intros c. unfold table_entry,CallDispatch.element. cbn [f_inst]. now rewrite absent,address.
Qed.

Lemma function_imports tfs items ins (w : store_record) vs :
  Forall function_import items ->
  Forall2 (fun imp t => module_import_typing
    (Build_t_context tfs [] [] [] [] [] [] None) (imp_desc imp) t = true)
    (map ContextDecoding.import_of items) ins ->
  seq.all2 (external_type_checker w) vs ins = true ->
  ext_t_globs ins = [] /\ ext_t_mems ins = [] /\ ext_tabs vs = [].
Proof.
  intros kinds. revert vs ins.
  induction kinds as [|[[name key] [idx|lo hi|lo hi|tag mut]] items kind more ih];
    try contradiction; intros vs ins typed checked;
    inversion typed as [|? t ? tail valid rest]; subst.
  - destruct vs; [now repeat split|discriminate].
  - destruct vs as [|[[i]|[i]|[i]|[i]] vs]; [discriminate|..];
      destruct t; try discriminate;
      apply Bool.andb_true_iff in checked as [_ ok]; exact (ih _ _ rest ok).
Qed.

Lemma blank d r next id :
  functions_alone d -> L.input r = d ->
  L.load id r Initialization.blank = Some next ->
  next = Initialization.blank /\
  ModuleValidation.data (L.sections d) = [] /\ ModuleValidation.elements (L.sections d) = [].
Proof.
  intros [_ [no_globals [no_table no_memory]]] same.
  unfold L.load, L.load_tables, L.load_memories, ModuleValidation.tabs, ModuleValidation.mems.
  rewrite same,no_globals,no_table,no_memory.
  destruct (L.select (L.memory_addrs r) _ _) as [[|i]|],
    (L.select (L.table_addrs r) _ _) as [[|j]|];
    destruct (ModuleValidation.data (L.sections d)), (ModuleValidation.elements (L.sections d));
    try discriminate; intros [= <-]; auto.
Qed.

Definition extend_code p id (w : store_record) wasm :=
  grow p id (length (s_funcs w))
    (match gather_m_f_types (mod_types wasm) (mod_funcs wasm) with
    | Some types => types | None => [] end).

Definition interface_at m owner wasm ins :=
  Interface m owner (ext_t_globs ins ++ map modglob_type (mod_globals wasm))
    (ext_t_mems ins ++ mod_mems wasm).

Definition start_entry (p : program) id refs extra :=
  forall i, ModuleValidation.startup extra = Some i ->
    exists a, p (F.address id refs i) a (Tf [] []).

Lemma extend supply bases providers w env st all p objects input d wasm vs u owner exports start r next :
  library bases providers w env st all p objects ->
  binary input d wasm ->
  E.bind env d (ModuleContext.linked (L.source d)) = Some r ->
  L.input r = d -> L.imports_at bases r vs ->
  interp_instantiate w wasm vs = Some (u,owner,exports,start) ->
  L.agrees (bases ++ [length (s_funcs w)]) next u ->
  let i := length env in
  exists ins,
    module_imports_typer (mod_types wasm) (mod_imports wasm) = Some ins /\
    let obj := interface_at (module_at supply i r) owner wasm ins in
    library (bases ++ [length (s_funcs w)]) (providers ++ [R.Provider (L.name d) exports]) u
      (env ++ [E.register i r st]) next (all ++ [module_at supply i r])
      (extend_code p i w wasm) (objects ++ [obj]) /\
    start_entry (extend_code p i w wasm) i (L.functions r) (L.sections d) /\
    (functions_alone d -> table (supply i) = None -> independent obj).
Proof.
  intros lib [pair (tfs & fs & gs & es & ds & fts & defs & ins & outs & encoded & shape & checked)]
    bound same imports ran after i.
  destruct lib as [len registry before fields index assembled].
  pose proof (proj1 registry) as size.
  pose proof (E.extend_registry _ _ _ _ _ r _ _ _ _ _ _ registry before imports
    ltac:(rewrite same; exact pair) ran) as registry'.
  rewrite same in registry'.
  destruct (checked_types _ _ _ _ _ _ _ _ _ _ checked ran) as [typed compatible].
  pose proof (checked_imports _ _ _ _ _ _ index (resolve _ _ _ _ _ fields bound)
    (proj1 (proj2 imports)) compatible) as checked_refs.
  pose proof (interp_instantiate_sound.interp_instantiate_imp_instantiate _ _ _ _ _ _ _ ran) as spec.
  destruct (instantiated _ _ _ _ _ _ _ spec) as (types & addresses & closures).
  subst wasm. pose (m := module_at supply i r).
  destruct (functions_typed _ _ _ _ _ _ _ _ _ _ _ _ (L.name d) (attach supply i r) encoded typed)
    as [signatures (C & types_ok & funcs & globals & memories & entries)].
  assert (body : m = guest (L.name d) (L.source d) (L.sections d) (attach supply i r)).
  { unfold m,module_at. now rewrite same. }
  rewrite <- body in entries,signatures.
  rewrite <- types_ok in signatures.
  assert (types' : inst_types owner = tc_types_t C) by (rewrite types_ok; exact types).
  pose proof (Initialization.function_count _ _ _ _ _ _ _ _ _ _ _ encoded) as count.
  pose (q := grow p i (length (s_funcs w)) fts).
  assert (calls : direct q i (L.functions r) owner (ext_t_funcs ins ++ fts)).
  { apply (resolve_indices _ _ _ _ _ _ _ _ (length fs) checked_refs addresses (eq_sym count)). }
  destruct (ModuleExecution.fields _ _ _ _ _ _ _ _ _ _ _ encoded) as [xs layout].
  assert (types_of : gather_m_f_types tfs fs = Some fts).
  { pose proof (SectionPayloads.code_bytes _ _ _ _ _ _ _ _ _ layout) as bodies.
    assert (exists bs, CodeSection.entries (ModuleContext.declarations (L.source d)) bs defs)
      as [bs entries_ok] by (destruct bodies; eauto).
    destruct (CodeSection.entries_functions _ _ _ _ _ entries_ok
      (SectionPayloads.function_types _ _ _ _ _ _ _ _ _ layout)) as (other & related & _ & gathered).
    rewrite (SectionPayloads.same_types _ _ _ _
      (ModuleExecution.functions_encoded _ _ _ _ _ _ _ _ _ _ _ encoded) related). exact gathered. }
  exists ins. split.
  { exact (ModuleCompleteness.imports_complete _ _ _
      (SectionPayloads.imported_types _ _ _ _ _ _ _ _ _ layout)). }
  cbn zeta. unfold extend_code,interface_at. fold m.
  rewrite <- globals,<- memories. cbn [ModuleValidation.build mod_funcs mod_types]. rewrite types_of.
  fold q. split.
  - constructor.
    + now rewrite !app_length,len.
    + exact registry'.
    + exact after.
    + refine (publish env st r _ p q owner ins outs fts fields (retained _ _ _ _) _ _ typed calls).
      * now rewrite same.
      * exact count.
    + unfold q,i. rewrite size.
      exact (extend_indexed _ _ _ _ _ _ _ _ _ index types' entries closures).
    + fold m. unfold q. replace i with (length all) by exact len.
      refine (append all w p objects m u owner C fs fts assembled entries signatures types' closures _).
      rewrite funcs,len. exact calls.
  - split.
    + pose proof (SectionPayloads.startup_bytes _ _ _ _ _ _ _ _ _ layout) as selected.
      unfold start_entry. destruct selected as [|bs j field hit]; [discriminate|].
      intros k [= <-]. destruct (calls _ _ hit) as (a & _ & provided). now exists a.
    + intros [only [vars [table_none memory_none]]] empty.
      destruct (function_imports _ _ _ _ _ only
        (SectionPayloads.imported_types _ _ _ _ _ _ _ _ _ layout) compatible)
        as (no_globals & no_memories & no_tabs).
      destruct (L.pair_effects _ _ _ _ _ _ _ _ pair ran) as
        (_ & _ & _ & values & allocated & alloc & _).
      destruct (R.ResourceAddresses.layout _ _ _ _ _ _ _ alloc) as [_ [_ tab]].
      pose proof (ModuleExecution.globals_encoded _ _ _ _ _ _ _ _ _ _ _ encoded) as globs.
      rewrite vars in globs. inversion globs; subst gs.
      unfold independent. cbn [global_types memory_types guest_instance LinkedExecution.owner].
      rewrite globals,memories,no_globals,no_memories,tab,no_tabs.
      cbn [ModuleValidation.build mod_globals mod_tables mod_mems].
      unfold ModuleValidation.tabs,ModuleValidation.mems. rewrite table_none,memory_none.
      repeat split; exact empty.
Qed.

Inductive encodings : list (list Byte.byte) -> list L.declaration -> list module -> Prop :=
| no_modules : encodings [] [] []
| decoded_module input d wasm inputs ds modules :
    binary input d wasm -> encodings inputs ds modules ->
    encodings (input :: inputs) (d :: ds) (wasm :: modules).

Lemma choose_all inputs ds :
  Forall2 (L.decoded_request UnicodeNames.utf8) inputs ds ->
  exists modules, encodings inputs ds modules.
Proof.
  intros decoded. induction decoded as [|input d inputs ds hit more [modules tail]].
  - exists []. constructor.
  - destruct (choose _ _ hit) as [wasm paired]. exists (wasm :: modules). now constructor.
Qed.

Definition data_free (supply : nat -> bindings) ds st objects :=
  (forall i, table (supply i) = None) ->
  Forall functions_alone ds -> st = Initialization.blank /\ Forall independent objects.

Lemma replay supply providers bases w ds modules providers' bases' u :
  E.links providers bases w ds modules providers' bases' u ->
  forall inputs env st all p objects,
    encodings inputs ds modules ->
    library bases providers w env st all p objects ->
    exists env' st' all' q objects',
      load supply env st all ds = Some (env',st',all') /\
      library bases' providers' u env' st' all' q objects' /\
      (st = Initialization.blank -> Forall independent objects -> data_free supply ds st' objects').
Proof.
  intros linked. induction linked as
    [providers bases w|providers bases w d wasm vs mid owner exports ds modules final end_bases u
      addresses loaded more ih]; intros inputs env st all p objects encoded current.
  - exists env,st,all,p,objects. split; [reflexivity|]. split; [exact current|].
    unfold data_free. auto.
  - inversion encoded as [|input decl module' tail ds' modules' first rest]; subst.
    destruct (E.prepare_next _ _ _ _ _ _ _ _ _ _ _ _
      (registry _ _ _ _ _ _ _ _ current) (stores _ _ _ _ _ _ _ _ current)
      (proj1 first) addresses loaded)
      as (r & next & bound & same & imports & placed & paired & start).
    destruct (extend supply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ current first
        bound same imports loaded paired) as (ins & _ & library' & _ & free).
    destruct (ih _ _ _ _ _ _ rest library') as (env' & st' & all' & result & objects' & built & lib & independent').
    exists env',st',all',result,objects'. split.
    + cbn [load]. rewrite bound,placed.
      destruct (E.start_target _ _) eqn:chosen; [contradiction|exact built].
    + split; [exact lib|]. intros initial prior none group.
      inversion group as [|? ? this later]; subst st.
      apply independent'; [exact (proj1 (blank _ _ _ _ this same placed))| |assumption|assumption].
      apply Forall_app. split; [exact prior|]. constructor; [now apply free|constructor].
Qed.

Definition empty_program : program := fun _ _ _ => False.
Lemma empty_library :
  library [] [] empty_store_record [] Initialization.blank [] empty_program [].
Proof.
  constructor.
  - reflexivity.
  - split; [reflexivity|constructor].
  - repeat split; constructor.
  - intros scope bad. contradiction.
  - intros addr a tf bad. contradiction.
  - intros later s u more q _ _ _ addr a tf bad. contradiction.
Qed.

(* Select by provider and export name on both sides. A re-export may
   refer to any earlier module. Resolve its defining address once, before
   seeing the argument values or budget. *)
Definition public_calls env providers all s (w : store_record) p :=
  forall name key a,
    R.lookup providers (name,key,Func 0) = Some (MED_func (Mk_funcidx a)) ->
    exists scope i m cl,
      nth_error (s_funcs w) a = Some cl /\
      E.find_field env (name,key,Func 0) = Some (scope,i) /\
      let addr := F.address (E.id scope) (E.refs scope) i in
      nth_error all (fst addr) = Some m /\
      p addr a (cl_type cl) /\
      forall args results caller budget, cl_type cl = Tf (map typeof args) results ->
        agreement all s w p true true caller results m addr a args budget.

Lemma member_field env name key t scope i :
  E.find_field env (name,key,Func t) = Some (scope,i) ->
  In scope env /\ R.field (R.provider_exports (E.public scope)) key 0 = Some i.
Proof.
  unfold E.find_field. destruct (List.find _ env) as [p|] eqn:chosen; [|discriminate].
  apply find_some in chosen as [member _].
  destruct (R.field _ _ _) as [j|] eqn:field; [|discriminate].
  intros [= <- <-]. now split.
Qed.

Lemma public_execution bases providers w env st all p objects s :
  library bases providers w env st all p objects ->
  initial_stores s w true -> Forall (connected s w p) objects ->
  public_calls env providers all s w p.
Proof.
  intros [_ [_ registered] _ visible index compiled] initial data name key a selected.
  pose proof (E.find_projected _ _ _ (name,key,Func 0) registered) as agreement.
  rewrite selected in agreement. destruct agreement as (scope & i & lookup & b & eq & projection).
  injection eq as <-.
  destruct (member_field _ _ _ _ _ _ lookup) as [member hit].
  destruct (visible _ member _ _ hit) as (c & tf & provided).
  destruct (index _ _ _ provided) as (flat & cl & stored & type).
  rewrite flat in projection. injection projection as ->.
  subst tf.
  pose proof (close _ _ _ _ _ compiled data) as ready.
  assert (exists m, nth_error all (fst (F.address (E.id scope) (E.refs scope) i)) = Some m)
    as [m here].
  { pose proof (ready _ _ _ provided) as installed.
    destruct (cl_type cl). destruct installed as (m & _ & _ & _ & _ & _ & _ & here & _).
    now exists m. }
  exists scope,i,m,cl. do 4 (split; [assumption|]). intros args results caller budget sig.
  apply invoke; [assumption|assumption|assumption|now rewrite <- sig].
Qed.

Theorem from_bytes inputs ds :
  Forall2 (L.decoded_request UnicodeNames.utf8) inputs ds ->
  exists modules, encodings inputs ds modules /\
    forall providers bases w supply,
      E.links [] [] empty_store_record ds modules providers bases w ->
      exists env st all p objects,
        load supply [] Initialization.blank [] ds = Some (env,st,all) /\
        library bases providers w env st all p objects /\
        data_free supply ds st objects /\
        forall s, initial_stores s w true -> Forall (connected s w p) objects ->
          closed all s w p true true /\ public_calls env providers all s w p.
Proof.
  intros decoded. destruct (choose_all _ _ decoded) as [modules pairs].
  exists modules. split; [assumption|]. intros providers bases w supply linked.
  destruct (replay supply _ _ _ _ _ _ _ _ linked _ _ _ _ _ _ pairs empty_library)
    as (env & st & all & p & objects & loaded & lib & free).
  exists env,st,all,p,objects. split; [exact loaded|]. split; [exact lib|].
  split; [now apply free; constructor|]. intros s stores data.
  split; [exact (close _ _ _ _ _ (definitions _ _ _ _ _ _ _ _ lib) data)|].
  exact (public_execution _ _ _ _ _ _ _ _ _ lib stores data).
Qed.

(* For a chain with only functions, no initial store, slot agreement,
   import indices, or resource bindings need to be supplied. *)
Theorem functions_only inputs ds :
  Forall2 (L.decoded_request UnicodeNames.utf8) inputs ds ->
  Forall functions_alone ds ->
  exists modules, encodings inputs ds modules /\
    forall providers bases w,
      E.links [] [] empty_store_record ds modules providers bases w ->
      exists env all p,
        load (fun _ => Initialization.fresh) [] Initialization.blank [] ds =
          Some (env,Initialization.blank,all) /\
        forall quota, let s := Initialization.empty quota in
          initial_stores s w true /\ closed all s w p true true /\
          public_calls env providers all s w p.
Proof.
  intros decoded only. destruct (from_bytes _ _ decoded) as [modules [encoded links]].
  exists modules. split; [assumption|]. intros providers bases w linked.
  destruct (links _ _ _ (fun _ => Initialization.fresh) linked)
    as (env & st & all & p & objects & built & lib & free & run).
  destruct (free (fun _ => eq_refl) only) as [-> detached].
  exists env,all,p. split; [assumption|]. intros quota s.
  assert (good : initial_stores s w true).
  { intros _. split.
    - exists bases,[]. exact (stores _ _ _ _ _ _ _ _ lib).
    - split; [constructor|discriminate]. }
  split; [assumption|]. apply (run _ good). apply Forall_forall. intros obj member.
  exact (unbound _ (proj1 (Forall_forall _ _) detached _ member) _ _ _).
Qed.

Print Assumptions functions_only.
