(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith NArith Lia.
From Wasm Require Import datatypes operations typing typing_inversion instantiation_spec
  instantiation_func interpreter_func.
From Proof Require Import IndexDecoding FunctionBridge BodyStream ContextDecoding HostExecution
  MeteredCalls EntryExecution CallExecution LinkedExecution LinkedPrograms.
From Proof Require Initialization Instantiation RuntimeImports GlobalValues SharedStore
  SegmentPlacement OffsetEvaluation StateAccess StoreViews.
Import ListNotations interpreter_func.EmptyHost.
Module A := ImportResolution.ResourceAddresses.
Module G := GlobalValues.
Module T := SegmentPlacement.
Local Opaque Nat.pow Nat.div Nat.modulo.

Lemma evaluate_get (w : store_record) owner j v :
  sglob_val w owner j = Some v ->
  interp_get_v w owner [BI_get_global j] = Some v.
Proof.
  intros hit. unfold interp_get_v,interpreter_ctx.Interpreter_ctx_extract.run_multi_step_raw,
    interpreter_ctx.run_multi_step_raw. simpl.
  generalize (eq_refl (sglob_val w owner j)).
  generalize (sglob_val w owner j) at 2 3.
  intros [x|] eq; [replace x with v by congruence; reflexivity|congruence].
Qed.

(* Both the initializer and offset languages have only constants and
   reads of immutable globals. Typing supplies the index and value type. *)
Lemma constant (w : store_record) owner C code t :
  M.names w (inst_globs owner) (tc_global C) ->
  const_exprs C code = true -> be_typing C code (Tf [] [t]) ->
  exists v, interp_get_v w owner code = Some v /\ typeof v = t.
Proof.
  intros named const legal.
  destruct (M.IP.const_exprs_impl _ _ _ const legal) as [e [-> single]].
  destruct e; try discriminate.
  - apply Get_global_typing in legal as (ty & found & types & _).
    cbn [seq.cat] in types. injection types as ->.
    destruct (nth_error (tc_global C) i) as [gt|] eqn:decl; [|discriminate].
    destruct (ModuleExecution.paired_right _ _ _ _ _ named decl) as (k & slot & good).
    unfold M.declared in good. rewrite nth_error_map in good.
    destruct (nth_error (s_globals w) k) as [g|] eqn:hit; [|discriminate].
    injection good as <-. injection found as <-.
    exists (g_val g). split; [apply evaluate_get|reflexivity].
    change (nth_error (A:=globaladdr) (inst_globs owner) i = Some k) in slot.
    unfold sglob_val,sglob,sglob_ind. rewrite slot. cbn [option_bind]. now rewrite hit.
  - apply BI_const_typing in legal. cbn [seq.cat] in legal. injection legal as ->.
    eexists. split; reflexivity.
Qed.

Lemma values (w : store_record) owner C gs ts :
  M.names w (inst_globs owner) (tc_global C) ->
  Forall2 (module_glob_typing C) gs ts ->
  exists vs, list_extra.those (seq.map (fun g => interp_get_v w owner (modglob_init g)) gs) =
    Some vs /\ map modglob_type gs = ts.
Proof.
  intros named typed. rewrite <- list_extra.those_those0.
  induction typed as [|[gt code] t gs ts [const [-> legal]] more (vs & ran & types)].
  - now exists [].
  - destruct (constant _ _ _ _ _ named const legal) as (v & value & _).
    exists (v::vs). cbn [seq.map list_extra.those0 modglob_init map modglob_type].
    now rewrite value,ran,types.
Qed.

Lemma offsets {X} (expr_of : X -> expr) (w : store_record) owner C parts :
  M.names w (inst_globs owner) (tc_global C) ->
  Forall (fun part => const_exprs C (expr_of part) = true /\
    be_typing C (expr_of part) (Tf [] [T_i32])) parts ->
  exists xs, list_extra.those (seq.map (fun part => interp_get_i32 w owner (expr_of part)) parts)
    = Some xs.
Proof.
  intros named legal. rewrite <- list_extra.those_those0.
  induction legal as [|part parts [const typed] rest [xs ran]]; [now exists []|].
  destruct (constant _ _ _ _ _ named const typed) as ([v|v|v|v] & got & ok); try discriminate.
  exists (v::xs). cbn [seq.map list_extra.those0]. unfold interp_get_i32 at 1. now rewrite got,ran.
Qed.

Lemma initial (w : store_record) wasm ins outs vs :
  module_typing wasm ins outs ->
  seq.all2 (external_type_checker w) vs ins = true ->
  exists xs, Instantiation.initial_globals w wasm vs = Some xs.
Proof.
  destruct wasm. intros (fts & gts & _ & _ & _ & legal & _) checked.
  destruct (values w (Build_instance [] [] [] [] (G.imports vs)) (ModuleContext.initial_context (ext_t_globs ins)) _ _
    (M.external_globals _ _ _ checked) legal) as (xs & got & _).
  now exists xs.
Qed.

Lemma allocated_names w wasm ins outs vs xs u owner exports :
  module_typing wasm ins outs ->
  seq.all2 (external_type_checker w) vs ins = true ->
  Instantiation.initial_globals w wasm vs = Some xs ->
  interp_alloc_module host_function_eqType w wasm vs xs = (u,owner,exports) ->
  M.names u (inst_globs owner) (ext_t_globs ins ++ map modglob_type (mod_globals wasm)).
Proof.
  intros typed checked init alloc.
  pose proof (M.initial_types _ _ _ _ _ _ typed checked init) as types.
  unfold Instantiation.initial_globals in init. apply properties.those_length in init.
  rewrite seq.size_map in init. symmetry in init.
  pose proof (proj1 (M.allocated _ _ _ _ _ _ _ init alloc)) as decl.
  rewrite types in decl. rewrite (proj1 (A.layout _ _ _ _ _ _ _ alloc)),init,Nat.min_id.
  pose proof (M.appended_names _ _ _ _ _ decl (M.external_globals _ _ _ checked)) as named.
  now rewrite map_length in named.
Qed.

Lemma evaluated wasm ins outs u owner :
  module_typing wasm ins outs ->
  M.names u (inst_globs owner) (ext_t_globs ins ++ map modglob_type (mod_globals wasm)) ->
  exists eo ds,
    list_extra.those (seq.map (fun e => interp_get_i32 u owner (modelem_offset e))
      (mod_elem wasm)) = Some eo /\
    list_extra.those (seq.map (fun d => interp_get_i32 u owner (moddata_offset d))
      (mod_data wasm)) = Some ds.
Proof.
  destruct wasm as [ts fs tabs mems gs es ds start imports exports].
  intros (fts & gts & _ & _ & _ & globals & elements & data & _) named.
  assert (map modglob_type gs = gts) as types.
  { clear -globals. induction globals as [|[t init] gt gs gts [_ [-> _]] _ ih];
      [reflexivity|cbn [map modglob_type]; now rewrite ih]. }
  cbn [mod_globals] in named. rewrite types in named.
  match type of elements with Forall (module_elem_typing ?C) _ => set (c := C) in * end.
  destruct (offsets modelem_offset u owner c es named) as [eo got].
  { eapply Forall_impl; [|exact elements]. intros [[i] code ids] [const [legal _]]. now split. }
  destruct (offsets moddata_offset u owner c ds named) as [off computed].
  { eapply Forall_impl; [|exact data]. intros [[i] code bytes] [const [legal _]]. now split. }
  now exists eo,off.
Qed.

(* Both kinds of segment are placed in slot zero of the module's own
   index space. For a nonempty list, recover the actual vector and the
   size that the runtime used to accept the writes. *)
Definition fits {X} (slots : list (list X)) (indices : list nat) refs words data parts :=
  parts = [] \/ exists i flat writes, nth_error indices 0 = Some i /\
    nth_error slots i = Some flat /\
    T.place OffsetEvaluation.value refs words (length flat) data parts = Some writes.

Lemma table_placement w history id refs old funcs d ids imported parts entries :
  B.choice (B.array w history) d ids imported ->
  I.entries id funcs refs old (A.table id imported d) parts = Some entries ->
  fits (G.tables w ++ map G.initial_slots (local_tables d))
    (ids ++ seq.iota (length (s_tables w)) (length (local_tables d))) refs old false parts.
Proof.
  intros choice. destruct parts as [|part parts]; [now left|].
  remember (part::parts) as chunks. unfold fits. intros accepted. right.
  destruct ids as [|k [|k' rest]]; cbn [B.choice] in choice; [| |contradiction].
  - subst imported. destruct d as [[n|lo hi|lo hi|tag mut]|]; try (subst chunks; discriminate).
    cbn [A.table I.entries] in accepted. destruct (T.place _ _ _ _ _ _) as [writes|] eqn:ok; [|discriminate].
    exists (length (s_tables w)),(G.initial_slots (Build_module_table
      (table_of lo hi))),writes.
    split; [reflexivity|]. split.
    + unfold G.tables. rewrite <- (map_length table_data (s_tables w)) at 1.
      apply D.next_slot.
    + unfold G.initial_slots. rewrite repeat_length. cbn [modtab_type tt_limits lim_min limits_of table_of].
      now rewrite Nat2N.id.
  - destruct choice as [-> (tab & owner & rows & actual & slot & ->)].
    cbn [A.table I.entries] in accepted. destruct (T.place _ _ _ _ _ _) as [writes|] eqn:ok; [|discriminate].
    exists k,(table_data tab),writes. split; [reflexivity|]. split; [|exact ok].
    rewrite app_nil_r. unfold G.tables. now rewrite nth_error_map,actual.
Qed.

Lemma memory_placement bases w s history refs old d ids imported parts result :
  L.agrees bases (StateAccess.view s history) w ->
  B.choice (B.buffer w) d ids imported ->
  A.memory I.image StoreViews.set imported d (memories s) refs old parts = Some result ->
  fits (G.buffers w ++ map G.initial_bytes (local_memories d))
    (ids ++ seq.iota (length (s_mems w)) (length (local_memories d))) refs old true parts.
Proof.
  intros paired choice. destruct parts as [|part parts]; [now left|].
  remember (part::parts) as chunks. unfold fits. intros accepted. right.
  destruct ids as [|k [|k' rest]]; cbn [B.choice] in choice; [| |contradiction].
  - subst imported. destruct d as [[n|lo hi|lo hi|tag mut]|]; try (subst chunks; discriminate).
    cbn [A.memory] in accepted. unfold I.image in accepted. cbn [fst] in accepted.
    destruct (T.place _ _ _ _ _ _) as [writes|] eqn:ok; [|discriminate].
    exists (length (s_mems w)),(G.initial_bytes (limits_of lo hi)),writes.
    split; [reflexivity|]. split.
    + replace (length (s_mems w)) with (length (G.buffers w)) by apply map_length.
      apply D.next_slot.
    + unfold G.initial_bytes. rewrite repeat_length. cbn [lim_min limits_of].
      now rewrite Nat2N.id,Nat.mul_comm.
  - destruct choice as [-> (mem & hit & ->)].
    cbn [A.memory fst] in accepted.
    destruct (nth_error (A:=A.linear) (memories s) k) as [m|] eqn:slot; [|discriminate].
    unfold I.image in accepted.
    destruct (T.place _ _ _ _ _ _) as [writes|] eqn:ok; [|discriminate].
    destruct (EntryExecution.paired _ _ _ _ _ (proj1 (proj2 paired))
      (StateAccess.projected s history k m slot)) as (flat & found & len & _).
    exists k,flat,writes. split; [reflexivity|]. split; [now rewrite app_nil_r|].
    now rewrite <- len.
Qed.

Lemma check_table (u : store_record) owner gs parts eo wasm refs words :
  Forall2 (ModuleValidation.element_match gs) parts (mod_elem wasm) ->
  Forall2 (T.resolved (OffsetEvaluation.value refs words)) parts eo ->
  fits (G.tables u) (inst_tab owner) refs words false parts ->
  check_bounds_elem host_function_eqType owner u wasm eo = true.
Proof.
  intros matched offsets [empty|(i & flat & writes & index & slot & ok)].
  - apply ModuleValidation.paired_length in matched,offsets. rewrite empty in matched,offsets.
    symmetry in matched,offsets. apply length_zero_iff_nil in matched,offsets.
    unfold check_bounds_elem. now rewrite matched,offsets.
  - unfold G.tables in slot. rewrite nth_error_map in slot.
    destruct (nth_error (s_tables u) i) as [tab|] eqn:hit; [|discriminate].
    injection slot as <-. rewrite (T.elements_agree _ _ _ _ _ _ owner u wasm tab
      ltac:(now exists i) matched offsets) in ok.
    now destruct (check_bounds_elem _ _ _ _ _).
Qed.

Lemma check_memory (u : store_record) owner gs parts ds wasm refs words :
  Forall2 (ModuleValidation.data_match gs) parts (mod_data wasm) ->
  Forall2 (T.resolved (OffsetEvaluation.value refs words)) parts ds ->
  fits (G.buffers u) (inst_memory owner) refs words true parts ->
  check_bounds_data host_function_eqType owner u wasm ds = true.
Proof.
  intros matched offsets [empty|(i & flat & writes & index & slot & ok)].
  - apply ModuleValidation.paired_length in matched,offsets. rewrite empty in matched,offsets.
    symmetry in matched,offsets. apply length_zero_iff_nil in matched,offsets.
    unfold check_bounds_data. now rewrite matched,offsets.
  - unfold G.buffers in slot. rewrite nth_error_map in slot.
    destruct (nth_error (s_mems u) i) as [mem|] eqn:hit; [|discriminate].
    injection slot as <-. rewrite map_length in ok.
    change (T.place OffsetEvaluation.value refs words (length (T.contents mem)) true parts = Some writes) in ok.
    rewrite (T.data_agree _ _ _ _ _ _ owner u wasm mem ltac:(now exists i) matched offsets) in ok.
    now destruct (check_bounds_data _ _ _ _ _).
Qed.

Lemma destinations bases w s history r b id wasm vs xs u owner exports out t :
  let d := L.input r in
  L.agrees bases (StateAccess.view s history) w ->
  L.imports_at bases r vs -> B.bound w history r b ->
  mod_tables wasm = ModuleValidation.tabs (L.source d) ->
  mod_mems wasm = ModuleValidation.mems (L.source d) ->
  Instantiation.initial_globals w wasm vs = Some xs ->
  interp_alloc_module host_function_eqType w wasm vs xs = (u,owner,exports) ->
  I.initialize id b s (L.source d) (L.sections d) = Some (out,t) ->
  fits (G.tables u) (inst_tab owner) (L.global_refs r) (G.words w) false
    (ModuleValidation.elements (L.sections d)) /\
  fits (G.buffers u) (inst_memory owner) (L.global_refs r) (G.words w) true
    (ModuleValidation.data (L.sections d)).
Proof.
  intros d paired [_ [_ [mem tab]]] [_ [refs [tabs mems]]] arrays buffers init alloc.
  unfold I.initialize. cbn zeta.
  destruct (A.globals _ _ _ _ _) as [[new vals]|]; [|discriminate].
  destruct (I.entries _ _ _ _ _ _) as [writes|] eqn:placed; [|discriminate].
  destruct (A.memory _ _ _ _ _ _ _ _) as [[ref ms]|] eqn:written; [|discriminate].
  intros _.
  unfold Instantiation.initial_globals in init. apply properties.those_length in init.
  rewrite seq.size_map in init. symmetry in init.
  destruct (G.allocation _ _ _ _ _ _ _ init alloc) as [_ [images slots]].
  destruct (A.layout _ _ _ _ _ _ _ alloc) as [_ [memory table]].
  assert (globals s = G.words w) as words by exact (proj1 paired).
  rewrite slots,images,table,memory,arrays,buffers,<- mem,<- tab,<- refs,<- words.
  split; [eapply table_placement|eapply memory_placement]; eassumption.
Qed.

(* This is the converse of the allocation argument in LinkedAllocation.
   Start with successful runtime initialization. Reconstruct the reference
   allocation, then show that neither reference bounds check can fail. *)
Theorem accepted bases w s history r b id input wasm vs ins outs out t :
  let d := L.input r in
  L.agrees bases (StateAccess.view s history) w ->
  L.imports_at bases r vs -> B.bound w history r b ->
  binary input d wasm -> module_typing wasm ins outs ->
  seq.all2 (external_type_checker w) vs ins = true ->
  I.initialize id b s (L.source d) (L.sections d) = Some (out,t) ->
  exists final owner exports start, interp_instantiate w wasm vs = Some (final,owner,exports,start).
Proof.
  intros d paired imported bound [_ (ts & fs & gs & es & ds & fts & defs & inputs & outputs &
    representation & shape & check)] legal checked loaded.
  destruct (proj2 (ModuleCompleteness.validation_exact _ _ _ _ check) _ _ legal) as [-> ->].
  destruct representation as [_ _ gm em dm].
  assert (mod_tables wasm = ModuleValidation.tabs (L.source d)) as tabs by now rewrite shape.
  assert (mod_mems wasm = ModuleValidation.mems (L.source d)) as mems by now rewrite shape.
  replace gs with (mod_globals wasm) in gm by now rewrite shape.
  replace es with (mod_elem wasm) in em by now rewrite shape.
  replace ds with (mod_data wasm) in dm by now rewrite shape.
  destruct (initial _ _ _ _ _ legal checked) as [xs init].
  destruct (interp_alloc_module host_function_eqType w wasm vs xs) as [[u owner] exports] eqn:alloc.
  pose proof (allocated_names _ _ _ _ _ _ _ _ _ legal checked init alloc) as named.
  destruct (evaluated _ _ _ _ _ legal named) as (eo & off & el & dat).
  destruct (destinations _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ paired imported bound tabs mems
    init alloc loaded) as [arrays buffers].
  destruct (G.initialized_globals _ _ _ _ _ _ _ _ _ _ (proj1 imported) gm init alloc)
    as (extra & vals & _ & _ & _ & agree).
  destruct (SharedStore.resolved_offsets _ _ _ _ _ _ _ _ _ _ _ _ _ checked (proj1 imported)
    agree em dm el dat) as [er dr].
  pose proof (check_table _ _ _ _ _ _ _ _ em er arrays) as eb.
  pose proof (check_memory _ _ _ _ _ _ _ _ dm dr buffers) as db.
  unfold interp_instantiate. rewrite (ModuleCompleteness.checker_complete _ _ _ legal),checked.
  unfold Instantiation.initial_globals in init. rewrite init,alloc. cbn beta iota zeta.
  rewrite el,dat,eb,db. do 4 eexists. reflexivity.
Qed.

Definition typed wasm := exists ins outs, module_typing wasm ins outs.

Lemma result_address ps (w : store_record) d wasm vs :
  B.result ps w d wasm = Some vs ->
  R.addresses ps (ModuleContext.linked (L.source d)) = Some vs.
Proof.
  unfold B.result. destruct (module_imports_typer _ _); [|discriminate].
  destruct (R.addresses _ _); [|discriminate].
  destruct (seq.all2 _ _ _); [now intros ->|discriminate].
Qed.

Lemma checked_imports input d wasm ps (w : store_record) vs ins outs :
  binary input d wasm -> module_typing wasm ins outs ->
  B.result ps w d wasm = Some vs ->
  seq.all2 (external_type_checker w) vs ins = true.
Proof.
  intros [_ (ts & fs & gs & es & ds & fts & defs & inputs & outputs &
    representation & shape & check)] legal bound.
  destruct (proj2 (ModuleCompleteness.validation_exact _ _ _ _ check) _ _ legal) as [-> _].
  pose proof (result_address _ _ _ _ _ bound) as names.
  pose proof (proj2 (D.imports_of _ _ _ _ _ _ _ _ _ _ _ representation)) as imps.
  unfold B.result in bound. rewrite names,shape in bound.
  cbn [ModuleValidation.build mod_imports mod_types ModuleValidation.imported] in bound.
  unfold ModuleValidation.imported in bound. rewrite imps in bound.
  now destruct (seq.all2 _ _ _).
Qed.

(* Import resolution runs before quota reservation and segment checks.
   Derive the precise outcome even when the reference rejects placement. *)
Theorem rejection ps bases w env s history all p objects input d wasm vs :
  world ps bases w env s history all p objects ->
  binary input d wasm -> typed wasm ->
  B.result ps w d wasm = Some vs ->
  interp_instantiate w wasm vs = None ->
  exists b, B.imports all s d = Some b /\
    I.initialize (length all) b s (L.source d) (L.sections d) = None.
Proof.
  intros state encoded (ins & outs & legal) success failure.
  pose proof (code _ _ _ _ _ _ _ _ _ state) as lib.
  pose proof (B.resolve_exact _ _ _ _ _ _ _ _ (names _ _ _ _ _ _ _ _ _ state)
    (proj2 (registry _ _ _ _ _ _ _ _ lib)) (exposed _ _ _ _ _ _ _ _ lib)
    (projection _ _ _ _ _ _ _ _ lib) (proj1 (ready _ _ _ _ _ _ _ _ _ state))
    (stores _ _ _ _ _ _ _ _ lib) (exported _ _ _ _ _ _ _ _ _ state) _ _ _ encoded) as decision.
  rewrite success in decision.
  destruct decision as (r & b & _ & resolved & <- & imported & bound).
  exists b. split; [exact resolved|].
  destruct (I.initialize _ _ _ _ _) as [[out t]|] eqn:init; [|reflexivity].
  pose proof (checked_imports _ _ _ _ _ _ _ _ encoded legal success) as checked.
  destruct (accepted _ _ _ _ _ _ _ _ _ _ _ _ _ _ (stores _ _ _ _ _ _ _ _ lib)
    imported bound encoded legal checked init) as (u & owner & exports & start & ran).
  congruence.
Qed.

Print Assumptions accepted.
Print Assumptions rejection.
