(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith NArith Lia.
From Wasm Require Import datatypes operations instantiation_spec instantiation_func interpreter_func.
From Proof Require Import IndexDecoding FunctionBridge BodyStream ContextDecoding HostExecution
  MeteredCalls EntryExecution CallExecution LinkedExecution.
From Proof Require LinkedAllocation LinkedMetadata RuntimeImports Initialization StateAccess StoreEffects.
Import ListNotations interpreter_func.EmptyHost.
Module I := Initialization.
Module P := LinkedAllocation.
Module M := LinkedMetadata.
Module B := RuntimeImports.
Module A := ImportResolution.ResourceAddresses.
Local Opaque Nat.pow Nat.div Nat.modulo.

Lemma next_slot {T} (xs : list T) x : nth_error (xs ++ [x]) (length xs) = Some x.
Proof. now rewrite nth_error_app2,Nat.sub_diag by lia. Qed.

Lemma entry k i (j : nat) : nth_error [j] i = Some k -> k = j.
Proof. destruct i as [|[|i]]; [now intros [= <-]|discriminate|discriminate]. Qed.

Definition arrays (ids : list nat) base d :=
  ids ++ seq.iota base (length (local_tables d)).
Definition buffers (ids : list nat) base d :=
  ids ++ seq.iota base (length (local_memories d)).

Section NewSlots.
Variables (w u : store_record) (history later : list L.history) (s t : store) (bases : list nat).
Hypothesis grew : M.grows w history s u later t.
Hypothesis paired : L.agrees bases (StateAccess.view t later) u.

Lemma new_table id ids d ref :
  length history = length (s_tables w) ->
  map fst later = map fst history ++ P.table_headers id d ->
  M.keeps (M.table_limits w ++ map M.maximum (local_tables d)) (M.table_limits u) ->
  B.choice (B.array w history) d ids ref ->
  let xs := arrays ids (length history) d in
  let tab := A.table id ref d in
  (xs = [] -> tab = None) /\
  (forall i k, nth_error xs i = Some k -> B.array u later k tab).
Proof.
  intros size mapped limits choice. unfold arrays.
  destruct ids as [|k [|j rest]]; cbn [B.choice] in choice; [| |contradiction].
  - subst ref. destruct d as [[n|lo hi|lo hi|tag mut]|].
    1,3,4,5: split; [reflexivity|intros [|i] a hit; discriminate].
    split; [discriminate|]. intros i k hit. rewrite (entry k i (length history) hit).
    change (B.array u later (length history) (Some (id,lo,hi))).
    assert (cap : option_map N.to_nat (option_map N.of_nat hi) = hi)
      by (destruct hi; [cbn [option_map]; now rewrite Nat2N.id|reflexivity]).
    rewrite <- cap at 1.
    eapply M.table_at; [exact paired| |].
    + rewrite mapped. rewrite <- (map_length fst history) at 1. apply next_slot.
    + apply limits. rewrite size. unfold M.table_limits.
      rewrite <- (map_length table_max_opt (s_tables w)) at 1. apply next_slot.
  - destruct choice as [-> given]. split; [discriminate|]. intros i a hit.
    rewrite (entry a i k hit). exact (M.keep_array _ _ _ _ _ _ _ grew paired _ _ given).
Qed.

Lemma new_memory ids d ref :
  length (memories s) = length (s_mems w) ->
  M.keeps (M.memory_limits w ++ map M.limit (local_memories d)) (M.memory_limits u) ->
  B.choice (B.buffer w) d ids ref ->
  let xs := buffers ids (length (memories s)) d in
  let mem := P.memory_ref (length (memories s)) ref d in
  forall i k, nth_error xs i = Some k -> B.buffer u k mem.
Proof.
  intros size limits choice. unfold buffers.
  destruct ids as [|k [|j rest]]; cbn [B.choice] in choice; [| |contradiction].
  - subst ref. destruct d as [[n|lo hi|lo hi|tag mut]|].
    1,2,4,5: intros [|i] k hit; discriminate.
    intros i k hit. rewrite (entry k i (length (memories s)) hit).
    assert (selected : nth_error (M.memory_limits u) (length (memories s)) =
      Some (Integers.Byte.zero,option_map N.of_nat hi)).
    { apply limits. rewrite size. unfold M.memory_limits,MemoryWrites.limits.
      rewrite <- (map_length MemoryWrites.memory_info (s_mems w)) at 1. apply next_slot. }
    unfold M.memory_limits,MemoryWrites.limits in selected. rewrite nth_error_map in selected.
    destruct (nth_error (s_mems u) _) as [m|] eqn:found; [|discriminate].
    exists m. split; [exact found|]. unfold MemoryWrites.memory_info in selected.
    injection selected as _ ->. destruct hi; [cbn [option_map]; now rewrite Nat2N.id|reflexivity].
  - destruct choice as [-> given]. intros i a hit. rewrite (entry a i k hit).
    exact (M.keep_buffer _ _ _ _ _ _ grew _ _ given).
Qed.
End NewSlots.

Definition imported_types ts items ins :=
  Forall (well_formed UnicodeNames.utf8 (length ts)) items /\
  module_imports_typer ts (map import_of items) = Some ins.

Lemma imports_of input source extra ts fs gs es ds fts defs ins :
  ModuleExecution.representation input source extra ts fs gs es ds fts defs ins ->
  imported_types ts (ModuleContext.linked source) ins.
Proof.
  intros [[sections layout] _ _ _ _].
  pose proof (SectionPayloads.import_bytes _ _ _ _ _ _ _ _ _ layout) as raw.
  pose proof (SectionPayloads.vector_accepts _ _ _ _
    (SectionPayloads.import_accepts _ _) raw) as decoded.
  split; [exact (vector_valid _ _ _ _ (external_valid _ _) decoded)|].
  exact (ModuleCompleteness.imports_complete _ _ _
    (SectionPayloads.imported_types _ _ _ _ _ _ _ _ _ layout)).
Qed.

Definition declarations wasm ins := ext_t_globs ins ++ map modglob_type (mod_globals wasm).

Lemma new_globals env w u wasm vs ins owner id r b s history next out t :
  let d := L.input r in
  let defs := ModuleContext.variables (L.source d) in
  E.bind env d (ModuleContext.linked (L.source d)) = Some r ->
  imported_types (mod_types wasm) (ModuleContext.linked (L.source d)) ins ->
  Forall2 (ModuleContext.corresponds (ext_t_globs ins)) defs (mod_globals wasm) ->
  seq.all2 (external_type_checker w) vs ins = true ->
  map A.slot (L.global_refs r) = GlobalValues.imports vs ->
  length (globals s) = length (s_globals w) ->
  M.declared u = M.declared w ++ map modglob_type (mod_globals wasm) ->
  P.allocation id r b s history next out t ->
  map A.slot (global_refs out) = inst_globs owner ->
  let scope := E.register id r (StateAccess.view s history) in
  E.slots scope = inst_globs owner /\
  (forall j g, nth_error (declarations wasm ins) j = Some g ->
    exists k tag mut, nth_error (global_refs out) j = Some (k,tag,mut) /\
      nth_error (inst_globs owner) j = Some k /\ nth_error (M.declared u) k = Some g) /\
  (forall j k, nth_error (E.slots scope) j = Some k ->
    B.variable u k (nth_error (global_refs out) j)).
Proof.
  intros d defs resolved [well typed] local checked imports size types allocated slots scope.
  destruct (P.globals_at _ _ _ _ _ _ _ _ allocated) as (created & xs & hit & bound).
  assert (addresses : E.slots scope = inst_globs owner).
  { rewrite <- slots,bound,map_app,(A.fresh_globals _ _ _ _ _ _ _ hit). reflexivity. }
  split; [exact addresses|]. rewrite addresses.
  apply M.variables_at; [|exact slots|].
  - rewrite <- addresses. unfold scope. cbn [E.register E.slots StateAccess.view L.globals].
    unfold defs,d in local. unfold declarations. rewrite imports,size,(ModuleValidation.paired_length _ _ _ local),<- (map_length modglob_type).
    exact (M.appended_names _ _ _ _ _ types (M.external_globals _ _ _ checked)).
  - unfold declarations. rewrite bound,!map_app,(M.imported_info _ _ _ _ _ _ well typed resolved).
    now rewrite (M.local_info _ _ _ _ _ _ _ _ local hit).
Qed.

Lemma addresses bases s history w r wasm vs values allocated owner exps :
  L.agrees bases (StateAccess.view s history) w ->
  L.imports_at bases r vs ->
  mod_tables wasm = ModuleValidation.tabs (L.source (L.input r)) ->
  mod_mems wasm = ModuleValidation.mems (L.source (L.input r)) ->
  interp_alloc_module host_function_eqType w wasm vs values = (allocated,owner,exps) ->
  let scope := E.register (length bases) r (StateAccess.view s history) in
  E.arrays scope = inst_tab owner /\ E.buffers scope = inst_memory owner.
Proof.
  intros paired [_ [_ [mem tab]]] tabs mems alloc scope.
  destruct (M.lengths _ _ _ _ paired) as [_ [nm nt]].
  destruct (A.layout _ _ _ _ _ _ _ alloc) as [_ [buffers arrays]].
  unfold scope. cbn [E.register E.arrays E.buffers StateAccess.view L.memories L.histories].
  now rewrite arrays,buffers,mem,tab,map_length,nt,nm,mems,tabs.
Qed.

Lemma required (w : store_record) vs ins wasm values allocated owner exps :
  seq.all2 (external_type_checker w) vs ins = true ->
  interp_alloc_module host_function_eqType w wasm vs values = (allocated,owner,exps) ->
  ext_t_mems ins ++ mod_mems wasm <> [] -> inst_memory owner <> [].
Proof.
  intros checked alloc present empty.
  destruct (A.layout _ _ _ _ _ _ _ alloc) as [_ [buffers _]].
  rewrite empty in buffers. symmetry in buffers. apply app_eq_nil in buffers as [imports locals].
  apply (f_equal (@length nat)) in imports,locals. rewrite map_length in imports.
  rewrite seq.size_iota in locals. apply length_zero_iff_nil in locals.
  subst. rewrite locals,app_nil_r in present. apply present.
  clear -checked imports. revert ins checked.
  induction vs as [|[[i]|[i]|[i]|[i]] vs ih]; intros [|[tf|t|mem|g] ins] checked;
    try discriminate; try reflexivity;
    apply Bool.andb_true_iff in checked as [_ tail]; exact (ih imports _ tail).
Qed.

(* Both the resolver and the recursive machine consume this instance.
   The former uses the public index vectors. The latter uses the very
   same addresses in the WasmCert instance of its native closures. *)
Definition instance_at r out :=
  let d := L.input r in guest (L.name d) (L.source d) (L.sections d) out.

Theorem resources input env bases w s history r b wasm ins vs u owner exports start next out t pages :
  let d := L.input r in let id := length bases in
  L.agrees bases (StateAccess.view s history) w ->
  M.capacities s w ->
  binary input d wasm ->
  module_imports_typer (mod_types wasm) (mod_imports wasm) = Some ins ->
  E.bind env d (ModuleContext.linked (L.source d)) = Some r ->
  L.imports_at bases r vs -> B.bound w history r b ->
  interp_instantiate w wasm vs = Some (u,owner,exports,start) ->
  P.allocation id r b s history next out t ->
  L.agrees (bases ++ [length (s_funcs w)]) next u ->
  let linked := instance_at r out in
  let final := P.reserved t pages in
  M.grows w history s u (L.histories next) final /\
  M.capacities final u /\
  B.slots u (L.histories next) (E.register id r (StateAccess.view s history)) linked /\
  M.linked (interface_at linked owner wasm ins) u (L.histories next) final.
Proof.
  intros d id prior caps encoded types bound imported binding ran allocated after linked final.
  destruct (L.pair_effects _ _ _ _ _ _ _ _ (proj1 encoded) ran) as
    (mems & tabs & _ & values & fresh & alloc & _ & _ & _ & _ & _ & effects).
  destruct encoded as [_ (ts & fs & gs & es & ds & fts & defs & inputs & outs & code & shape & checked)].
  pose proof (imports_of _ _ _ _ _ _ _ _ _ _ _ code) as imports.
  assert (module_imports_typer (mod_types wasm) (mod_imports wasm) = Some inputs) as selected
    by (rewrite shape; exact (proj2 imports)).
  rewrite selected in types. injection types as <-.
  rename inputs into ins.
  assert (typed_imports : imported_types (mod_types wasm) (ModuleContext.linked (L.source d)) ins)
    by (rewrite shape; exact imports).
  destruct (checked_types _ _ _ _ _ _ _ _ _ _ checked ran) as [typed compatible].
  pose proof (M.metadata _ _ _ _ _ _ _ _ _ (ModuleCompleteness.checker_complete _ _ _ typed)
    typed ran) as layout.
  pose proof (M.grows_after _ _ _ _ _ _ _ _ _ _ _ pages allocated layout) as grew.
  assert (bounds : I.bounds_ok (ModuleContext.memory (L.source d))).
  { apply (I.decoded_bounds input _ (L.sections d)).
    exact (proj1 (ModuleExecution.accepted_execution _ _ _ _ _ _ _ _ _ _ _ _
      (L.name d) b code ltac:(rewrite <- shape; exact typed))). }
  pose proof (M.capacities_after _ _ _ _ _ _ _ _ _ _ _ _ pages caps layout mems bounds allocated after)
    as caps'.
  split; [exact grew|]. split; [exact caps'|].
  destruct (M.lengths _ _ _ _ prior) as [ng [nm nt]].
  destruct (addresses _ _ _ _ _ _ _ _ _ _ _ prior imported tabs mems alloc) as [tables memories].
  destruct (effects _ (proj1 imported)) as (new & xs & created & addresses & _).
  assert (map A.slot (global_refs out) = inst_globs owner) as globals.
  { destruct (P.globals_at _ _ _ _ _ _ _ _ allocated) as (extra & ys & hit & same).
    pose proof (proj1 prior) as words. change (HostExecution.globals s = GlobalValues.words w) in words.
    rewrite words in hit. fold d in hit. rewrite created in hit. injection hit as <- <-.
    now rewrite same. }
  assert (global_match : Forall2 (ModuleContext.corresponds (ext_t_globs ins))
      (ModuleContext.variables (L.source d)) (mod_globals wasm)).
  { rewrite shape. exact (ModuleExecution.globals_encoded _ _ _ _ _ _ _ _ _ _ _ code). }
  destruct (new_globals _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bound typed_imports global_match compatible
      (proj1 imported) ng (proj1 layout) allocated globals) as [_ [read public]].
  pose proof (P.tables _ _ _ _ _ _ _ _ allocated) as headers.
  pose proof (P.array_at _ _ _ _ _ _ _ _ allocated) as array.
  pose proof (P.buffer_at _ _ _ _ _ _ _ _ allocated) as buffer.
  pose proof (P.view _ _ _ _ _ _ _ _ allocated) as view.
  rewrite <- view in after.
  change (L.agrees (bases ++ [length (s_funcs w)]) (StateAccess.view final (L.histories next)) u) in after.
  destruct layout as [_ [memory_limits table_limits]].
  rewrite tabs in table_limits. rewrite mems in memory_limits.
  destruct binding as [_ [_ [table_choice memory_choice]]].
  destruct (new_table _ _ _ _ _ _ _ grew after id _ _ _ nt headers table_limits table_choice)
    as [none table_slots].
  pose proof (new_memory _ _ _ _ _ _ grew _ _ _ nm memory_limits memory_choice) as memory_slots.
  rewrite <- array in table_slots,none. cbn zeta in memory_slots. fold d in buffer. rewrite <- buffer in memory_slots.
  change (arrays (L.table_addrs r) (length history) (ModuleContext.table (L.source d)) = inst_tab owner)
    in tables.
  cbn [E.register E.buffers StateAccess.view L.memories] in memories.
  rewrite map_length in memories.
  change (buffers (L.memory_addrs r) (length (HostExecution.memories s)) (ModuleContext.memory (L.source d)) = inst_memory owner) in memories.
  split.
  - constructor; [exact table_slots| |exact public].
    cbn [E.register E.buffers StateAccess.view L.memories]. rewrite map_length. exact memory_slots.
  - split.
    + split; [exact read|]. intros present.
      assert (inst_memory owner <> []) as nonempty
        by exact (required _ _ _ _ _ _ _ _ compatible alloc present).
      destruct (inst_memory owner) as [|k ks] eqn:inst; [contradiction|].
      destruct (M.usable _ _ _ _ caps' (memory_slots 0 k ltac:(rewrite memories; reflexivity)))
        as (cap & max & ref & high & limit).
      exists k,cap,max. split; [exact ref|]. cbn [interface_at LinkedExecution.owner]. now rewrite inst.
    + unfold P.table_bound. cbn [interface_at guest_instance LinkedExecution.owner].
      destruct (inst_tab owner) as [|k ks]; [now apply none|].
      fold d in table_slots. exact (table_slots 0 k ltac:(now rewrite tables)).
Qed.
