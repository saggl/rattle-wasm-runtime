(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia.
From Wasm Require Import datatypes operations typing instantiation_spec interpreter_func.
From Proof Require Import IndexDecoding FunctionBridge BodyStream HostExecution
  MeteredCalls EntryExecution StructuredExecution CallExecution.
From Wasm Require instantiation_properties.
From Proof Require StoreEffects StateExecution ModuleEncoding.
Module IP := instantiation_properties.
Import ListNotations interpreter_func.EmptyHost.
Local Notation tags := TypingBridge.Indexed.tags_of.
Local Notation flatten := TypingBridge.Indexed.flatten_groups.

Lemma paired_right {A B} (R : A -> B -> Prop) xs ys i y :
  Forall2 R xs ys -> nth_error ys i = Some y ->
  exists x, nth_error xs i = Some x /\ R x y.
Proof.
  intros rel. revert i. induction rel as [|a b xs ys ab more ih]; intros [|i] hit; try discriminate.
  - injection hit as ->. exists a. now split.
  - exact (ih i hit).
Qed.

Lemma declaration_at fs fts i fn tf :
  nth_error fs i = Some fn -> nth_error fts i = Some tf ->
  let 'Mk_typeidx id := modfunc_type fn in
  nth_error (TypingBridge.Indexed.declarations fs fts) i = Some (id,tags tf).
Proof.
  revert i fts. induction fs as [|[[j] ts body] fs ih];
    intros [|i] [|ty fts] found hit; try discriminate.
  - injection found as <-. injection hit as <-. reflexivity.
  - exact (ih _ _ found hit).
Qed.

(* The Core rules remove the opcode restriction entirely. This proof
   traverses the actual nested syntax emitted by the decoder. *)
Local Notation full := (linked_scope true true).

Lemma leaf_supported op bs i :
  FunctionBridge.instruction op bs i -> supported full i = true.
Proof.
  intros ins. destruct ins; try reflexivity.
  - match goal with r : row _ _ _ _ |- _ =>
      cbn [row seq combine In] in r;
      destruct r as [e|[e|[e|[e|[e|[]]]]]]; inversion e; subst; reflexivity
    end.
  - match goal with r : access_at _ _ |- _ =>
      pose proof (in_combine_r _ _ _ _ r) as possible;
      cbn [StackTyping.accesses In] in possible;
      repeat destruct possible as [<-|possible]; first [reflexivity|contradiction]
    end.
  - match goal with r : FunctionBridge.numeric _ _ |- _ =>
      pose proof (in_combine_r _ _ _ _ r) as possible;
      assert (test : forallb (fun row => match row with
        | Some j => supported full j | None => false end) StackTyping.instructions = true)
        by (vm_compute; reflexivity);
      apply forallb_forall with (x:=Some i) in test; [exact test|exact possible]
    end.
Qed.

Theorem all_supported tree instrs :
  corresponds tree instrs -> forallb (supported full) instrs = true.
Proof.
  intros corr. induction corr as
    [|op bs i rest code ins _ tail|op rs inner rest xs ys cases small _ inside _ tail|
      rs yes no rest xs ys zs small _ left _ right _ tail].
  - reflexivity.
  - cbn [forallb]. now rewrite (leaf_supported _ _ _ ins),tail.
  - destruct cases as [->|[->| ->]]; cbn [B.Scope forallb supported]; now rewrite inside,tail.
  - cbn [B.Choice forallb supported]. now rewrite left,right,tail.
Qed.

Definition executable mutable core fn :=
  forallb (supported (linked_scope mutable core)) (modfunc_body fn).
Definition fragment mutable core fs :=
  if (mutable && core)%bool then True else forallb (executable mutable core) fs = true.

(* Every function in the validated module uses the same context.
   An index into its signatures identifies both the original flat
   function body and the corresponding typed WasmCert code. *)
Definition functions_at m C fs fts :=
  forall i ps rs, nth_error fts i = Some (Tf ps rs) ->
  exists id groups tree instrs,
    let fn := Build_module_func (Mk_typeidx id) (flatten groups) instrs in
    nth_error fs i = Some fn /\
    entry_body m i id ps rs groups tree /\
    corresponds tree instrs /\ FunctionTyping.small rs = true /\
    module_func_typing C fn (Tf ps rs).

Lemma functions_ready m C fs fts defs :
  funcs m = TypingBridge.Indexed.declarations fs fts ->
  types m = map tags (tc_types_t C) ->
  code m = Wasm (map CodeSection.flatten defs) ->
  Forall2 same_function defs fs ->
  Forall2 (module_func_typing C) fs fts ->
  (forall ps rs, In (Tf ps rs) (tc_types_t C) -> FunctionTyping.small rs = true) ->
  functions_at m C fs fts.
Proof.
  intros declarations sigs bodies paired_defs legal small i ps rs hit.
  destruct (paired_right _ _ _ _ _ legal hit) as (fn & found & typed).
  destruct (paired_right _ _ _ _ _ paired_defs found) as (d & emitted & corr).
  destruct corr as [id groups tree instrs region].
  pose proof (declaration_at _ _ _ _ _ found hit) as declared.
  destruct typed as [bound [same valid]].
  assert (lookup : nth_error (tc_types_t C) id = Some (Tf ps rs)).
  { rewrite (nth_error_nth' _ (Tf [] []) (ssrbool.elimT ssrnat.ltP bound)).
    now rewrite (ssrbool.elimT eqtype.eqP same). }
  exists id,groups,tree,instrs. split; [assumption|]. split.
  - unfold entry_body. rewrite declarations,sigs,nth_error_map,lookup. split; [exact declared|].
    split; [reflexivity|]. exists (map CodeSection.flatten defs).
    split; [assumption|now rewrite nth_error_map,emitted].
  - split; [assumption|]. split; [apply (small ps); exact (nth_error_In _ _ lookup)|].
    exact (conj bound (conj same valid)).
Qed.

Definition decoded_functions m tfs fs fts ins wasm :=
  types m = map tags tfs /\
  exists C, tc_types_t C = tfs /\ tc_func_t C = ext_t_funcs ins ++ fts /\
    tc_global C = ext_t_globs ins ++ map modglob_type (mod_globals wasm) /\
    tc_memory C = ext_t_mems ins ++ mod_mems wasm /\
    functions_at m C fs fts.

(* The same witnesses name the encoded fields, the module that was
   typed, and the functions and initializers used in instantiation. *)
Record representation input source extra tfs fs gs es ds fts defs ins : Prop := {
  fields : exists xs, SectionPayloads.encoding UnicodeNames.utf8 input source extra tfs fts defs ins xs;
  functions_encoded : Forall2 same_function defs fs;
  globals_encoded : Forall2 (ModuleContext.corresponds (ext_t_globs ins)) (ModuleContext.variables source) gs;
  elements_encoded : Forall2 (ModuleValidation.element_match (ext_t_globs ins)) (ModuleValidation.elements extra) es;
  data_encoded : Forall2 (ModuleValidation.data_match (ext_t_globs ins)) (ModuleValidation.data extra) ds
}.

Definition validates source tfs fs gs fts defs :=
  seq.all (FunctionBridge.validate tfs fs gs (ModuleValidation.imported source)
    (ModuleValidation.tabs source) (ModuleValidation.mems source) fts) defs = true.

Lemma functions_typed input source extra tfs fs gs es ds fts defs ins outs name bindings :
  representation input source extra tfs fs gs es ds fts defs ins ->
  let wasm := ModuleValidation.build source tfs fs gs es ds extra in
  module_typing wasm ins outs ->
  decoded_functions (guest name source extra bindings) tfs fs fts ins wasm.
Proof.
  intros [[xs layout] paired_defs _ _ _] wasm typed_module.
  pose proof (SectionPayloads.type_tags _ _ _ _ _ _ _ _ _ layout) as sigs.
  pose proof (SectionPayloads.code_bytes _ _ _ _ _ _ _ _ _ layout) as code_ok.
  assert (exists bs, CodeSection.entries (ModuleContext.declarations source) bs defs)
    as [bs entries_ok] by (destruct code_ok; eauto).
  destruct (CodeSection.entries_functions _ _ _ _ _ entries_ok
      (SectionPayloads.function_types _ _ _ _ _ _ _ _ _ layout)) as (other & related & decl & types).
  rewrite <- (SectionPayloads.same_types _ _ _ _ paired_defs related) in types.
  assert (declared : TypingBridge.Indexed.declarations fs fts = ModuleContext.declarations source).
  { rewrite <- decl. unfold TypingBridge.Indexed.declarations.
    now rewrite (SectionPayloads.same_indices _ _ paired_defs), (SectionPayloads.same_indices _ _ related). }
  split; [exact sigs|].
  unfold wasm in typed_module.
  destruct typed_module as (actual & gts & typed & _ & _ & globals & _).
  pose proof (proj1 (ModuleCompleteness.functions_complete _ _ _ typed eq_refl eq_refl)) as gather.
  cbn [tc_types_t] in gather. rewrite types in gather. injection gather as <-.
  match type of typed with Forall2 (module_func_typing ?C) _ _ => exists C end.
  split; [reflexivity|]. split; [reflexivity|].
  split; [now rewrite <- (proj1 (ModuleCompleteness.globals_complete _ _ _ globals))|].
  split; [reflexivity|].
  apply (functions_ready _ _ _ _ defs); [exact (eq_sym declared)|exact sigs| |exact paired_defs|exact typed|].
  - unfold guest. cbn [code]. now rewrite (SectionPayloads.rendered _ _ _ _ _ _ _ _ _ layout).
  - exact (FunctionSections.signatures_core _ _ (SectionPayloads.type_bytes _ _ _ _ _ _ _ _ _ layout)).
Qed.

Theorem decoded input source extra :
  ModuleValidation.decode UnicodeNames.utf8 (bytes input) = Some (source,extra) ->
  exists tfs fs gs es ds fts defs ins outs,
    representation input source extra tfs fs gs es ds fts defs ins /\
    (validates source tfs fs gs fts defs <->
      module_typing (ModuleValidation.build source tfs fs gs es ds extra) ins outs).
Proof.
  intros hit.
  destruct (ModuleEncoding.decoded_validation _ _ _ _ hit) as
    (xs & tfs & fs & gs & fts & defs & ins & es & ds & outs & layout & paired & glob &
      elem & dat & checked & unique).
  exists tfs,fs,gs,es,ds,fts,defs,ins,outs. split; [constructor; [now exists xs|..]; assumption|].
  unfold validates. rewrite checked. split; [|intros typed; now exists ins,outs].
  intros (inputs & outputs & typed). destruct (unique _ _ typed) as [<- <-]. exact typed.
Qed.

(* Derive the entire native closure slice from the specification's
   allocation and initialization rules, including a nonempty old store. *)
Definition addresses vs base count :=
  map (fun '(Mk_funcidx i) => i) (ext_funcs vs) ++ IP.gen_index base count.

Lemma allocated (old next : store_record) wasm vs values owner exports :
  alloc_module host_function_eqType old wasm vs values (next,owner,exports) = true ->
  length values = length (mod_globals wasm) ->
  inst_types owner = mod_types wasm /\
  inst_funcs owner = addresses vs (length (s_funcs old)) (length (mod_funcs wasm)) /\
  s_funcs next = s_funcs old ++
    map (fun fn => IP.gen_func_instance host_function_eqType fn owner) (mod_funcs wasm).
Proof.
  unfold alloc_module. intros alloc size.
  repeat match type of alloc with
    context [let '(_,_) := ?p in _] => destruct p eqn:?
  end.
  repeat rewrite Bool.andb_true_iff in alloc.
  destruct alloc as [[[[[[same types] funcs] _] _] _] _].
  apply (ssrbool.elimT eqtype.eqP) in same,types,funcs.
  match goal with
  | f : alloc_funcs _ _ _ _ = _, t : alloc_tabs _ _ _ = _,
    m : alloc_mems _ _ _ = _, g : alloc_globs _ _ _ _ = _ |- _ =>
    apply IP.alloc_func_gen_index in f as [indices [created _]];
    apply IP.alloc_tab_gen_index in t as [_ [_ [tabs _]]];
    apply IP.alloc_mem_gen_index in m as [_ [_ [mems _]]];
    apply IP.alloc_glob_gen_index in g as [_ [_ [globals _]]]; [|exact size]
  end.
  split; [assumption|]. split.
  - unfold addresses. now rewrite funcs,map_app,indices.
  - now rewrite same, <- globals, <- mems, <- tabs.
Qed.

Lemma instantiated (old w : store_record) wasm vs owner exports start :
  instantiate host_function_eqType host_instance old wasm vs (w,owner,exports,start) ->
  inst_types owner = mod_types wasm /\
  inst_funcs owner = addresses vs (length (s_funcs old)) (length (mod_funcs wasm)) /\
  s_funcs w = s_funcs old ++
    map (fun fn => IP.gen_func_instance host_function_eqType fn owner) (mod_funcs wasm).
Proof.
  intros (ins & outs & hs & next & values & eo & ds & _ & _ & alloc & globals &
    _ & _ & _ & _ & _ & finish).
  apply (ssrbool.elimT eqtype.eqP) in finish.
  rewrite finish. erewrite <- (proj1 (IP.init_mems_preserve host_function_eqType _ _ _ _ _ eq_refl)).
  erewrite <- (proj1 (IP.init_tabs_preserve host_function_eqType _ _ _ _ _ eq_refl)).
  apply (allocated _ _ _ _ _ _ _ alloc). symmetry.
  exact (ModuleValidation.paired_length _ _ _ globals).
Qed.

Definition local_program index base fts : program :=
  fun addr a tf => fst addr = index /\ a = base + snd addr /\ nth_error fts (snd addr) = Some tf.

Definition slots s m w owner index base fts :=
  forall c, let k := Wasm_int.nat_of_uint i32m c in
    let element := CallDispatch.element (MemoryExecution.layout w) (Build_frame [] owner) c in
    match table_entry s m k with
    | None => element = None
    | Some addr => exists a tf, element = Some a /\ local_program index base fts addr a tf
    end.

Lemma no_table s m w owner index base fts :
  table (refs m) = None -> inst_tab owner = [] ->
  slots s m w owner index base fts.
Proof.
  intros missing empty c. unfold table_entry,CallDispatch.element. cbn [f_inst]. now rewrite missing,empty.
Qed.

Lemma local_address index i :
  ImportResolution.FunctionAddresses.address index [] i = (index,i).
Proof.
  unfold ImportResolution.FunctionAddresses.address, ImportResolution.FunctionAddresses.get_or.
  rewrite Nat.sub_0_r. now destruct i.
Qed.

Definition resources s w m owner gs ms :=
  StateExecution.links (map StoreEffects.maximum (memories s)) (MemoryExecution.layout w)
    m owner gs ms.

Definition slice (w : store_record) base owner fs :=
  forall i fn, nth_error fs i = Some fn ->
    nth_error (s_funcs w) (base+i) =
      Some (IP.gen_func_instance host_function_eqType fn owner).

Lemma stored_slice (w : store_record) prior owner fs :
  s_funcs w = prior ++ map (fun fn => IP.gen_func_instance host_function_eqType fn owner) fs ->
  slice w (length prior) owner fs.
Proof.
  intros store i fn found. rewrite store,nth_error_app2 by lia.
  rewrite Nat.add_sub_swap by lia.
  now rewrite Nat.sub_diag,Nat.add_0_l,nth_error_map,found.
Qed.

Lemma native owner C id ts body tf :
  inst_types owner = tc_types_t C ->
  module_func_typing C (Build_module_func (Mk_typeidx id) ts body) tf ->
  IP.gen_func_instance host_function_eqType (Build_module_func (Mk_typeidx id) ts body) owner =
    FC_func_native owner tf ts body.
Proof.
  destruct tf. intros types [_ [same _]].
  unfold IP.gen_func_instance. cbn [modfunc_type modfunc_locals modfunc_body].
  now rewrite types,(ssrbool.elimT eqtype.eqP same).
Qed.

(* The definitions occupy a contiguous range in the reference store.
   Imported functions affect the caller's indices but never this range. *)
Lemma definition_slice all m s w index fs fts C owner base mutable core program :
  nth_error all index = Some m ->
  functions_at m C fs fts -> fragment mutable core fs ->
  slice w base owner fs ->
  bindings_match s w program mutable m C index owner ->
  forall addr a tf, local_program index base fts addr a tf ->
    installed all s w program mutable core addr a tf.
Proof.
  intros loaded entries enabled store bindings.
  pose proof (proj1 (proj2 (proj2 bindings))) as types.
  intros [mid i] a [ps rs] [same [at_i found]]. cbn [fst snd] in *. subst mid a.
  destruct (entries _ _ _ found) as (id & groups & tree & body & hit & entry & corr & small & typed).
  exists m,id,groups,tree,body,owner,C. do 5 (split; [assumption|]). split.
  - unfold fragment in enabled. destruct (mutable && core)%bool eqn:complete.
    + apply Bool.andb_true_iff in complete as [-> ->]. exact (all_supported _ _ corr).
    + apply forallb_forall with (x:=Build_module_func (Mk_typeidx id) (flatten groups) body) in enabled;
      [exact enabled|exact (nth_error_In _ _ hit)].
  - split.
    + rewrite (store _ _ hit). now rewrite (native _ _ _ _ _ _ types typed).
    + exact bindings.
Qed.

Lemma closures all m s w index fs fts C owner prior mutable core :
  nth_error all index = Some m ->
  functions (refs m) = [] -> tc_func_t C = fts ->
  types m = map tags (tc_types_t C) ->
  functions_at m C fs fts -> fragment mutable core fs ->
  inst_types owner = tc_types_t C ->
  inst_funcs owner = IP.gen_index (length prior) (length fs) ->
  s_funcs w = prior ++ map (fun fn => IP.gen_func_instance host_function_eqType fn owner) fs ->
  slots s m w owner index (length prior) fts ->
  (mutable = true -> resources s w m owner (tc_global C) (tc_memory C)) ->
  closed all s w (local_program index (length prior) fts) mutable core.
Proof.
  intros loaded no_imports funcs sigs entries enabled types addresses store table links.
  refine (definition_slice all m s w index fs fts C owner (length prior) mutable core _
    loaded entries enabled (stored_slice _ _ _ _ store) _).
  split; [exact links|]. split; [|exact (conj types (conj sigs table))].
  intros j [params results] at_j. rewrite funcs in at_j.
  destruct (entries _ _ _ at_j) as (k & locals & code & instrs & fn & _).
  exists (length prior+j). rewrite addresses,no_imports,local_address.
  split; [apply IP.gen_index_lookup; apply nth_error_Some; congruence|].
  unfold local_program. now cbn [fst snd].
Qed.

(* The instantiation premise supplies actual function addresses, including
   the offset of every closure in a nonempty WasmCert store. The table
   premise is only about data, never the outcome of an indirect call. *)
Definition executions mutable core m ins fts wasm :=
  ext_t_funcs ins = [] -> functions (refs m) = [] ->
  forall all index s (old w : store_record) vs owner exports start,
    let base := length (s_funcs old) in
    nth_error all index = Some m -> ext_funcs vs = [] ->
    instantiate host_function_eqType host_instance old wasm vs (w,owner,exports,start) ->
    slots s m w owner index base fts ->
    initial_stores s w mutable ->
    (mutable = true -> resources s w m owner
      (ext_t_globs ins ++ map modglob_type (mod_globals wasm))
      (ext_t_mems ins ++ mod_mems wasm)) ->
    forall i args rs caller budget, nth_error fts i = Some (Tf (map typeof args) rs) ->
      agreement all s w (local_program index base fts) mutable core caller rs m (index,i) (base+i) args budget.

Lemma install mutable core input source extra tfs fs gs es ds fts defs ins outs name bindings
    all index s (old w : store_record) vs owner exports start :
  representation input source extra tfs fs gs es ds fts defs ins ->
  let wasm := ModuleValidation.build source tfs fs gs es ds extra in
  let m := guest name source extra bindings in
  module_typing wasm ins outs -> fragment mutable core fs ->
  ext_t_funcs ins = [] -> functions bindings = [] ->
  nth_error all index = Some m -> ext_funcs vs = [] ->
  instantiate host_function_eqType host_instance old wasm vs (w,owner,exports,start) ->
  slots s m w owner index (length (s_funcs old)) fts ->
  (mutable = true -> resources s w m owner
    (ext_t_globs ins ++ map modglob_type (mod_globals wasm))
    (ext_t_mems ins ++ mod_mems wasm)) ->
  closed all s w (local_program index (length (s_funcs old)) fts) mutable core.
Proof.
  intros encoded wasm m typed enabled no_functions empty loaded externals allocation table links.
  destruct (functions_typed _ _ _ _ _ _ _ _ _ _ _ _ name bindings encoded typed)
    as [sigs (C & types & context & globals & memories & entries)].
  rewrite no_functions in context.
  destruct (instantiated _ _ _ _ _ _ _ allocation) as (owner_types & addresses_ok & store).
  unfold addresses in addresses_ok. rewrite externals in addresses_ok.
  apply (closures all m s w index fs fts C owner (s_funcs old) mutable core);
    first [assumption|rewrite types; assumption|rewrite globals,memories; assumption].
Qed.

Lemma execute_typed mutable core input source extra tfs fs gs es ds fts defs ins outs name bindings :
  representation input source extra tfs fs gs es ds fts defs ins ->
  let wasm := ModuleValidation.build source tfs fs gs es ds extra in
  module_typing wasm ins outs -> fragment mutable core fs ->
  executions mutable core (guest name source extra bindings) ins fts wasm.
Proof.
  intros encoded wasm typed enabled no_functions empty all index s old w vs owner exports start base
    loaded externals allocation table initial links i args rs caller budget found.
  pose proof (install mutable core _ _ _ _ _ _ _ _ _ _ _ _ name bindings
    all index s old w vs owner exports start encoded typed enabled no_functions empty
    loaded externals allocation table links) as ready.
  apply invoke; [assumption|exact initial|exact loaded|]. unfold local_program. now cbn [fst snd].
Qed.

Theorem from_bytes mutable core input source extra name bindings :
  ModuleValidation.decode UnicodeNames.utf8 (bytes input) = Some (source,extra) ->
  exists tfs fs gs es ds fts defs ins outs,
    let wasm := ModuleValidation.build source tfs fs gs es ds extra in
    representation input source extra tfs fs gs es ds fts defs ins /\
    (validates source tfs fs gs fts defs <-> module_typing wasm ins outs) /\
    (validates source tfs fs gs fts defs -> fragment mutable core fs ->
      executions mutable core (guest name source extra bindings) ins fts wasm).
Proof.
  intros hit. destruct (decoded _ _ _ hit) as
    (tfs & fs & gs & es & ds & fts & defs & ins & outs & encoded & checked).
  exists tfs,fs,gs,es,ds,fts,defs,ins,outs. split; [exact encoded|]. split; [exact checked|].
  intros valid. exact (execute_typed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ encoded (proj1 checked valid)).
Qed.

(* Start instead with a particular well-typed module and its encoding.
   Keep the supplied bodies, globals, elements, data, and function types
   throughout, without asking for decoder or validator success. *)
Theorem accepted_execution input source extra tfs fs gs es ds fts defs ins outs name bindings :
  representation input source extra tfs fs gs es ds fts defs ins ->
  let wasm := ModuleValidation.build source tfs fs gs es ds extra in
  module_typing wasm ins outs ->
  ModuleValidation.decode UnicodeNames.utf8 (bytes input) = Some (source,extra) /\
  validates source tfs fs gs fts defs /\
  executions true true (guest name source extra bindings) ins fts wasm.
Proof.
  intros encoded wasm typed.
  destruct (fields _ _ _ _ _ _ _ _ _ _ _ encoded) as [xs layout].
  destruct (SectionPayloads.accepted _ _ _ _ _ _ _ _ _ _ _ _ _ _ layout
    (functions_encoded _ _ _ _ _ _ _ _ _ _ _ encoded) typed) as [hit valid].
  split; [exact hit|]. split; [exact valid|].
  exact (execute_typed true true _ _ _ _ _ _ _ _ _ _ _ _ _ _ encoded typed I).
Qed.

Print Assumptions accepted_execution.
Print Assumptions instantiated.
Print Assumptions from_bytes.

(* In a module with no imported functions the only participating
   instance is the selected one, even if other modules are installed.
   This applies to every return, trap and resource limit. *)
Theorem private_slots all m index base fts s w mutable core caller rs i args budget out billed :
  nth_error all index = Some m ->
  agreement all s w (local_program index base fts) mutable core caller rs m (index,i) (base+i) args budget ->
  run all (index,i) (map GlobalValues.word args) s budget = (out,billed) ->
  let t := StoreEffects.final_store out in
  StateExecution.outside m s t /\ output t = output s /\ entries t = entries s.
Proof.
  intros here agreed actual t.
  destruct (final_state _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ agreed actual) as [after paired].
  assert (only : forall other, participates all (local_program index base fts) other -> other = m).
  { intros other (addr & a & tf & [where_at _] & lookup).
    rewrite where_at,here in lookup. now injection lookup. }
  split; [|exact (conj (fixed_output _ _ _ _ _ _ _ paired) (fixed_entries _ _ _ _ _ _ _ paired))].
  destruct (isolation _ _ _ _ _ _ _ paired) as [mems globals]. split; intros j apart.
  - apply mems. intros other linked. now rewrite (only other linked).
  - apply globals. intros other linked. now rewrite (only other linked).
Qed.

Print Assumptions private_slots.
