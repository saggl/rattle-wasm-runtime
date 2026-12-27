(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia.
From Wasm Require Import datatypes operations instantiation_spec instantiation_func.
From Proof Require Import IndexDecoding FunctionBridge BodyStream CodeSection FunctionSections
  ModuleFraming ContextDecoding ModuleContext ModuleValidation ModuleCompleteness.
From Proof Require CoreFunctions CoreSections CoreInitializers UnicodeNames SectionPayloads
  ModuleExecution ModuleUniqueness ModuleEncoding LinkedStartup LinkedPlacement.
Import ListNotations.
Module F := CoreFunctions.
Module S := CoreSections.
Module G := CoreInitializers.
Module P := SectionPayloads.
Local Opaque Nat.pow Nat.div Nat.modulo.

(* Core 1.0 §5.5 and §3.4. The eleven payloads refer to the same module.
   The two vectors describing functions must agree even if one section
   is absent. Names retain their UTF-8 bytes and segments retain their
   complete offset expressions. *)
Record grammar input xs ts imports fs tab mem gs exports start es ds : Prop := {
  framing : S.container input xs;
  types : F.vector F.signature (lookup 1 xs) ts;
  external : F.vector S.external (lookup 2 xs) imports;
  functions : F.declarations (lookup 3 xs) fs;
  tables : F.vector (S.resource Tables) (lookup 4 xs) (as_list tab);
  memories : F.vector (S.resource Memories) (lookup 5 xs) (as_list mem);
  globals : F.vector G.global_entry (lookup 6 xs) gs;
  labels : F.vector S.export_entry (lookup 7 xs) exports;
  startup : S.start (lookup 8 xs) start;
  elements : F.vector G.element_entry (lookup 9 xs) es;
  code : F.vector F.function_code (lookup 10 xs) fs;
  data : F.vector G.data_entry (lookup 11 xs) ds
}.

(* WasmCert v1.0 does not impose all Core side conditions. In particular
   only imported, immutable globals may occur in segment offsets. *)
Definition valid input wasm :=
  exists xs ts imports fs tab mem gs exports start es ds ins outs,
    grammar input xs ts imports fs tab mem gs exports start es ds /\
    wasm = Build_module ts fs (local_tables tab) (local_memories mem) gs es ds
      (option_map start_of start) (map import_of imports) (map export_of exports) /\
    module_typing wasm ins outs /\
    Forall F.single ts /\ NoDup (map label exports) /\
    length (ext_t_tabs ins) + length (as_list tab) <= 1 /\
    length (ext_t_mems ins) + length (as_list mem) <= 1 /\
    Forall (fun e => G.constant (ext_t_globs ins) (modelem_offset e)) es /\
    Forall (fun d => G.constant (ext_t_globs ins) (moddata_offset d)) ds.

Lemma import_counts ts items ins input :
  counted (P.sequence (P.external_bytes UnicodeNames.utf8 (length ts))) input items ->
  module_imports_typer ts (map import_of items) = Some ins ->
  length (ext_t_tabs ins) = ContextDecoding.count Tables items /\
  length (ext_t_mems ins) = ContextDecoding.count Memories items /\
  sources items = map source_tag (ext_t_globs ins).
Proof.
  intros raw typed. pose proof (P.vector_accepts _ _ _ _ (P.import_accepts _ _) raw) as decoded.
  pose proof (vector_valid _ _ _ _ (external_valid _ _) decoded) as wf.
  destruct (import_types _ _ _ wf) as (found & hit & rest). rewrite typed in hit. now injection hit as ->.
Qed.

Lemma globals_typed gs defs gts :
  Forall2 (module_glob_typing (initial_context gs)) defs gts ->
  Forall (G.legal_global gs) defs /\ gts = gather_m_g_types defs.
Proof.
  intros typed. split; [|symmetry; exact (proj1 (globals_complete _ _ _ typed))].
  induction typed as [|[t init] tg defs gts [constant [-> ok]] more ih];
    constructor; [now repeat split|assumption].
Qed.

Lemma both {X} (A B : X -> Prop) xs :
  Forall A xs -> Forall B xs -> Forall (fun x => A x /\ B x) xs.
Proof.
  rewrite !Forall_forall. firstorder.
Qed.

Lemma context_inputs xs m ts ins :
  signatures m = map I.tags_of ts ->
  counted (P.sequence (P.external_bytes UnicodeNames.utf8 (length ts))) (lookup 2 xs) (linked m) ->
  sources (linked m) = map source_tag (ext_t_globs ins) ->
  P.resources Tables (linked m) (lookup 4 xs) (table m) ->
  P.resources Memories (linked m) (lookup 5 xs) (memory m) ->
  counted (P.sequence (P.initializer_bytes (map source_tag (ext_t_globs ins))))
    (lookup 6 xs) (variables m) ->
  context_sections UnicodeNames.utf8 xs m.
Proof.
  intros sigs imps tags tabs mems globals. unfold context_sections. rewrite sigs,map_length,tags.
  split; [exact (P.vector_accepts _ _ _ _ (P.import_accepts _ _) imps)|].
  split; [now apply P.definition_accepts|]. split; [now apply P.definition_accepts|].
  exact (P.vector_accepts _ _ _ _ (P.global_accepts _) globals).
Qed.

(* This direction cannot assume any section parses, that a decoder tree
   exists or that the early checks on indices have already succeeded. *)
Theorem complete input wasm :
  valid input wasm -> ModuleUniqueness.represents input wasm /\ LinkedPlacement.typed wasm.
Proof.
  intros (xs & ts & items & fs & tab & mem & gs & exps & start & es & ds & ins & outs &
    [frame types imports funcs tables memories globals exports startup elements code data] &
    -> & legal & single & fresh & one_table & one_mem & elem_offsets & data_offsets).
  split; [|now exists ins,outs].
  destruct legal as (fts & gts & typed & _ & _ & gtyped & etyped & dtyped & styped & ityped & xtyped).
  destruct (globals_typed _ _ _ gtyped) as [legal_globals ->].
  set (ctx := context ts gs (local_tables tab) (local_memories mem) fts ins).
  change (Forall2 (module_func_typing ctx) fs fts) in typed.
  destruct (F.code_section _ _ _ _ typed code) as (defs & layout & pairs & resolved & ids).
  destruct (G.globals _ _ _ globals legal_globals) as (raw & gbytes & gpair).
  pose (m := Decoded (map I.tags_of ts) items (I.declarations fs fts) tab mem raw (map flatten defs)).
  pose proof (proj1 (functions_complete _ _ _ typed eq_refl eq_refl)) as gather.
  pose proof (imports_complete _ _ _ ityped) as imported_types.
  pose proof (S.import_section _ _ _ _ imports ityped) as ibytes.
  change (gather_m_f_types ts fs = Some fts) in gather.
  cbn [tc_types_t] in imported_types,ibytes.
  destruct (import_counts _ _ _ _ ibytes imported_types) as (nt & nm & sources_ok).
  assert (P.resources Tables items (lookup 4 xs) tab) as tbytes.
  { split; [now apply S.resource_exact|now rewrite <- nt]. }
  assert (P.resources Memories items (lookup 5 xs) mem) as mbytes.
  { split; [now apply S.resource_exact|now rewrite <- nm]. }
  pose proof (context_inputs xs m ts ins eq_refl ibytes sources_ok tbytes mbytes gbytes) as inputs.
  pose proof (context_sizes _ _ _ _ _ _ _ _ inputs eq_refl gather imported_types gpair) as bounds.
  change (sizes ctx (counts items) (defined_counts m)) in bounds.
  destruct (defined_sizes _ _ _ inputs) as [table_size mem_size].
  assert (length (tc_table ctx) <= 1) as table_limit.
  { unfold ctx,context,I.module_context. cbn [tc_table]. rewrite app_length,map_length.
    change (length (ext_t_tabs ins) + length (tabs m) <= 1).
    rewrite <- table_size. unfold m. cbn [table]. now destruct tab. }
  assert (length (tc_memory ctx) <= 1) as mem_limit.
  { unfold ctx,context,I.module_context. cbn [tc_memory]. rewrite app_length.
    change (length (ext_t_mems ins) + length (mems m) <= 1).
    rewrite <- mem_size. unfold m. cbn [memory]. now destruct mem. }
  destruct (G.elements (ext_t_globs ins) ctx (gather_m_g_types gs) _ _ eq_refl table_limit
    elements (both _ _ _ elem_offsets etyped)) as (raw_e & ebytes & epair).
  destruct (G.data (ext_t_globs ins) ctx (gather_m_g_types gs) _ _ eq_refl mem_limit
    data (both _ _ _ data_offsets dtyped)) as (raw_d & dbytes & dpair).
  pose proof (S.export_section ctx m _ _ _ bounds exports xtyped) as xbytes.
  destruct bounds as [f [t [memory_size _]]]. rewrite f,t in ebytes. rewrite memory_size in dbytes.
  exists m,(Extra exps start raw_e raw_d),ts,fs,gs,es,ds,fts,defs,ins. split; [|reflexivity].
  constructor; [|exact pairs|exact gpair|exact epair|exact dpair]. exists xs.
  constructor; [now apply S.container_exact|now apply F.type_section|reflexivity|exact ibytes|
    exact ityped| |exact resolved|exact tbytes|exact mbytes|exact gbytes|exact xbytes|
    exact fresh|exact (S.start_section ctx _ _ startup styped)|exact ebytes|exact layout|
    reflexivity|exact dbytes].
  change (counted indices (lookup 3 xs) (map fst (I.declarations fs fts))).
  rewrite ids. now apply F.function_section.
Qed.

Theorem sound input wasm :
  ModuleUniqueness.represents input wasm -> LinkedPlacement.typed wasm -> valid input wasm.
Proof.
  intros (m & x & ts & fs & gs & es & ds & fts & defs & ins &
    [[xs encoding] pairs gpair epair dpair] & ->) (actual & outs & legal).
  destruct encoding as [frame types sigs imports imported_ok funcs resolved [tables one_tab] [memories one_mem]
    globals exports fresh startup elements code raw data].
  assert (actual = ins) as ->.
  { destruct legal as (tf & tg & _ & _ & _ & _ & _ & _ & _ & imps & _).
    apply imports_complete in imps,imported_ok. cbn [tc_types_t] in imps,imported_ok. congruence. }
  destruct (import_counts _ _ _ _ imports (imports_complete _ _ _ imported_ok)) as (nt & nm & _).
  destruct (F.read_code _ _ _ _ code pairs) as [bodies ids].
  destruct (G.read_elements _ _ _ _ _ _ elements epair) as [elems eoffsets].
  destruct (G.read_data _ _ _ _ _ data dpair) as [segments doffsets].
  apply F.type_section in types as [types single].
  exists xs,ts,(linked m),fs,(table m),(memory m),gs,(ModuleValidation.labels x),(ModuleValidation.startup x),es,ds,ins,outs.
  split.
  - constructor.
    + now apply S.container_exact.
    + exact types.
    + now apply S.read_imports with (length ts).
    + apply F.function_section. now rewrite <- ids.
    + now apply S.resource_exact.
    + now apply S.resource_exact.
    + exact (G.read_globals _ _ _ _ globals gpair).
    + now apply S.read_exports with m.
    + exact (S.read_start _ _ _ startup).
    + exact elems.
    + exact bodies.
    + exact segments.
  - split; [reflexivity|]. split; [assumption|]. now rewrite nt,nm; auto 6.
Qed.

Theorem exact_module input wasm :
  valid input wasm <-> ModuleUniqueness.represents input wasm /\ LinkedPlacement.typed wasm.
Proof. split; [apply complete|intros [layout legal]; now apply sound]. Qed.

Theorem unique input wasm other : valid input wasm -> valid input other -> wasm = other.
Proof.
  intros first second. exact (ModuleUniqueness.unique_module _ _ _
    (proj1 (complete _ _ first)) (proj1 (complete _ _ second))).
Qed.

(* Keep the actual WasmCert module, in addition to the boolean decision.
   This rules out accepting a valid encoding but executing different code. *)
Theorem decision raw item :
  LinkedStartup.validates raw item ->
  (LinkedStartup.checked item <> None <-> exists wasm, valid (snd raw) wasm) /\
  (forall wasm, valid (snd raw) wasm -> exists d, item = LinkedStartup.Decoded d wasm true).
Proof.
  intros checked. split.
  - rewrite (LinkedStartup.admission _ _ checked).
    split; intros [wasm ok]; exists wasm; now apply exact_module.
  - intros wasm ok. destruct (complete _ _ ok) as [rep typed].
    destruct checked as [_ checked]. destruct item as [name|d other accepted].
    + contradiction (LinkedStartup.no_module _ (proj1 checked) _ rep).
    + pose proof (LinkedStartup.represented _ _ _ _ checked) as encoded.
      rewrite (ModuleUniqueness.unique_module _ _ _ rep encoded) in typed |- *.
      destruct (LinkedStartup.exact_validation _ _ _ _ checked) as [_ iff_valid].
      exists d. now rewrite (proj2 iff_valid typed).
Qed.

Print Assumptions decision.
