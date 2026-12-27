(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia.
From Wasm Require Import datatypes operations type_checker type_checker_reflects_typing
  instantiation_spec instantiation_func.
From Wasm Require interp_instantiate_sound.
From Proof Require Import IndexDecoding FunctionBridge BodyStream CodeSection FunctionSections
  ModuleFraming ContextDecoding ModuleContext ModuleValidation.
Import ListNotations.
Local Open Scope bool_scope.

(* The pinned development proves module checker soundness. For the
   converse, reconstruct the intermediate types from a typing derivation,
   including the exact order of the imports and exports. *)
Lemma collect {A B} (f : A -> option B) (R : A -> B -> Prop) xs ys :
  (forall x y, R x y -> f x = Some y) ->
  Forall2 R xs ys -> list_extra.those (map f xs) = Some ys.
Proof.
  intros check items. rewrite <- list_extra.those_those0.
  induction items; [reflexivity|]. cbn [map list_extra.those0].
  now rewrite (check _ _ H), IHitems.
Qed.

Lemma check_list {A} (f : A -> bool) (P : A -> Prop) xs :
  (forall x, P x -> f x = true) ->
  Forall P xs -> seq.all f xs = true.
Proof.
  intros check items. induction items; [reflexivity|].
  cbn [seq.all]. now rewrite (check _ H), IHitems.
Qed.

Lemma check_pairs {A B} (f : A -> bool) (R : A -> B -> Prop) xs ys :
  (forall x y, R x y -> f x = true) ->
  Forall2 R xs ys -> seq.all f xs = true.
Proof.
  intros check items. induction items; [reflexivity|].
  cbn [seq.all]. now rewrite (check _ _ H), IHitems.
Qed.

Lemma imports_complete c xs ts :
  Forall2 (fun imp t => module_import_typing c (imp_desc imp) t = true) xs ts ->
  module_imports_typer (tc_types_t c) xs = Some ts.
Proof.
  unfold module_imports_typer. apply collect. intros imp t.
  unfold module_import_typing, module_import_typer.
  destruct (imp_desc imp) as [i|tab|mem|g], t; try discriminate.
  - destruct (ssrnat.leq (S i) (length (tc_types_t c))); [|discriminate].
    destruct (nth_error (tc_types_t c) i); [|discriminate]. cbn [andb].
    intros same. now rewrite (ssrbool.elimT eqtype.eqP same).
  - intros both. apply Bool.andb_true_iff in both as [same ok].
    now rewrite ok, (ssrbool.elimT eqtype.eqP same).
  - intros both. apply Bool.andb_true_iff in both as [same ok].
    now rewrite ok, (ssrbool.elimT eqtype.eqP same).
  - intros same. now rewrite (ssrbool.elimT eqtype.eqP same).
Qed.

Lemma exports_complete c xs ts :
  Forall2 (fun exp t => module_export_typing c (modexp_desc exp) t = true) xs ts ->
  module_exports_typer c xs = Some ts.
Proof.
  unfold module_exports_typer. apply collect. intros exp t.
  unfold module_export_typing, module_export_typer.
  destruct (modexp_desc exp) as [[i]|[i]|[i]|[i]], t; try discriminate;
    intros both; apply Bool.andb_true_iff in both as [bound ty]; rewrite bound;
    match type of ty with
    | context [nth_error ?xs i] => destruct (nth_error xs i); [|discriminate]
    end; now rewrite (ssrbool.elimT eqtype.eqP ty).
Qed.

Lemma functions_complete c fs fts :
  Forall2 (module_func_typing c) fs fts -> tc_local c = [] -> tc_label c = [] ->
  gather_m_f_types (tc_types_t c) fs = Some fts /\
  seq.all (module_func_type_checker c) fs = true.
Proof.
  intros items empty unlabeled. split.
  - unfold gather_m_f_types. eapply collect; [|exact items].
    intros [[i] locals body] [ps rs] [bound [same _]].
    unfold gather_m_f_type. cbn [modfunc_type]. rewrite bound.
    rewrite (nth_error_nth' _ (Tf [] []) (ssrbool.elimT ssrnat.ltP bound)).
    now rewrite (ssrbool.elimT eqtype.eqP same).
  - eapply check_pairs; [|exact items].
    intros [[i] locals body] [ps rs] [bound [same typed]].
    unfold module_func_type_checker. rewrite bound.
    rewrite (nth_error_nth' _ (Tf [] []) (ssrbool.elimT ssrnat.ltP bound)).
    rewrite (ssrbool.elimT eqtype.eqP same), empty, unlabeled.
    now apply (ssrbool.introT (b_e_type_checker_reflects_typing _ _ _)).
Qed.

Lemma globals_complete c gs gts :
  Forall2 (module_glob_typing c) gs gts ->
  gather_m_g_types gs = gts /\ seq.all (module_glob_type_checker c) gs = true.
Proof.
  intros items. induction items as [|[t init] tg gs gts entry more [types rest]].
  - now split.
  - destruct entry as [constant [-> typed]]. split.
    + change (t :: gather_m_g_types gs = t :: gts). now rewrite types.
    + cbn [seq.all module_glob_type_checker]. rewrite constant, rest, Bool.andb_true_r.
      now apply (ssrbool.introT (b_e_type_checker_reflects_typing _ _ _)).
Qed.

Lemma elements_complete c xs :
  Forall (module_elem_typing c) xs -> seq.all (module_elem_type_checker c) xs = true.
Proof.
  apply check_list. intros [[i] es js] [constant [typed [bound init]]].
  unfold module_elem_type_checker. rewrite constant, bound, init,
    (ssrbool.introT (b_e_type_checker_reflects_typing _ _ _) typed). reflexivity.
Qed.

Lemma data_complete c xs :
  Forall (module_data_typing c) xs -> seq.all (module_data_type_checker c) xs = true.
Proof.
  apply check_list. intros [[i] es data] [constant [typed bound]].
  unfold module_data_type_checker. rewrite constant, bound,
    (ssrbool.introT (b_e_type_checker_reflects_typing _ _ _) typed). reflexivity.
Qed.

Theorem checker_complete wasm inputs outputs :
  module_typing wasm inputs outputs ->
  module_type_checker wasm = Some (inputs,outputs).
Proof.
  destruct wasm as [ts fs tabs mems gs els data start imports exports].
  intros (fts & gts & funcs & tables & memories & globals & elements & segments & starts & imps & exps).
  destruct (functions_complete _ _ _ funcs eq_refl eq_refl) as [types bodies].
  destruct (globals_complete _ _ _ globals) as [gt gs_ok].
  apply imports_complete in imps. apply exports_complete in exps.
  apply elements_complete in elements. apply data_complete in segments.
  cbn [tc_types_t] in imps, types.
  unfold module_type_checker, module_tab_type_checker, module_memory_type_checker,
    module_start_type_checker.
  now rewrite types, imps, gt, bodies, tables, memories, gs_ok, elements, segments, starts, exps.
Qed.

Theorem checker_iff wasm inputs outputs :
  module_type_checker wasm = Some (inputs,outputs) <-> module_typing wasm inputs outputs.
Proof. split; [apply interp_instantiate_sound.module_type_checker_sound|apply checker_complete]. Qed.

Theorem validation_exact wasm accepted inputs outputs :
  checked wasm accepted inputs outputs ->
  (accepted = true <-> exists ins outs, module_typing wasm ins outs) /\
  (forall ins outs, module_typing wasm ins outs -> ins = inputs /\ outs = outputs).
Proof.
  intros [check sound]. destruct accepted.
  - split.
    + split; [intros ok; exists inputs,outputs; now apply sound|reflexivity].
    + intros ins outs typed. apply checker_complete in typed. rewrite check in typed.
      inversion typed. now split.
  - split.
    + split; [discriminate|]. intros (ins & outs & typed).
      apply checker_complete in typed. congruence.
    + intros ins outs typed. apply checker_complete in typed. congruence.
Qed.

(* Assemble the witnesses computed by the separate section decoders.
   The type/function/code relation is the independent binary layout in
   FunctionSections.decode_exact. Other section readers are still inputs. *)
Definition assembled check input m x :=
  exists xs tfs fts defs,
    format check true input xs /\
    counted type_entries (lookup 1 xs) tfs /\ signatures m = map I.tags_of tfs /\
    counted indices (lookup 3 xs) (map fst (declarations m)) /\
    Forall2 (resolved tfs) (declarations m) fts /\
    section (declarations m) (lookup 10 xs) defs /\ bodies m = map flatten defs /\
    context_sections check xs m /\ remaining_sections check (selected xs) m x.

Lemma assembly_complete check input m x :
  assembled check input m x -> decode check (bytes input) = Some (m,x).
Proof.
  intros (xs & tfs & fts & defs & framed & types_ok & sigs & decls & resolved_ok &
    layout & body & [imps [tabs_ok [mems_ok globals_ok]]] & [exp [st [els data_ok]]]).
  assert (header : container check true (bytes input) = Some (selected xs)).
  { apply container_exact. now exists xs. }
  assert (functions_ok : FunctionSections.decode (lookup 1 xs) (lookup 3 xs) (lookup 10 xs) =
      Some (signatures m,declarations m,bodies m)).
  { apply decode_exact. exists tfs,fts,defs. auto 8. }
  unfold FunctionSections.decode, decode_payloads in functions_ok.
  destruct (type_section _) as [ts|] eqn:ty; [|discriminate].
  destruct (Functions.vector (Functions.function _) _) as [ds|] eqn:fn; [|discriminate].
  destruct (CodeSection.code _ _) as [raw|] eqn:co; [|discriminate].
  injection functions_ok as ts_ok ds_ok raw_ok. subst ts ds raw.
  unfold decode. rewrite header. cbn [selected types imports functions ModuleFraming.tables
    ModuleFraming.memories globals]. rewrite ty, imps, fn, tabs_ok, mems_ok, globals_ok.
  unfold assemble. cbn beta iota zeta.
  unfold total, defined_counts in exp, els, data_ok.
  unfold count_at, get_or in els, data_ok. cbn [fst snd nth] in els, data_ok.
  cbn [ModuleFraming.exports ModuleFraming.start ModuleFraming.elements data_segments selected]
    in exp, st, els, data_ok.
  cbn [ModuleFraming.exports ModuleFraming.start ModuleFraming.elements data_segments selected
    ModuleFraming.code fst snd].
  rewrite exp, st, els, data_ok, co. destruct m, x. reflexivity.
Qed.

Lemma gathered tfs fs fts :
  gather_m_f_types tfs fs = Some fts ->
  Forall2 (resolved tfs) (I.declarations fs fts) fts.
Proof.
  unfold gather_m_f_types. rewrite <- list_extra.those_those0.
  revert fts. induction fs as [|[[i] locals body] fs ih]; intros fts.
  - intros [= <-]. constructor.
  - cbn [map list_extra.those0 gather_m_f_type modfunc_type].
    destruct (ssrnat.leq (S i) (length tfs)); [|discriminate].
    destruct (nth_error tfs i) eqn:at_i; [|discriminate].
    destruct (list_extra.those0 _) as [rest|]; [|discriminate].
    intros [= <-]. constructor; [split; [exact at_i|reflexivity]|now apply ih].
Qed.

Theorem assembly_exact check input m x :
  decode check (bytes input) = Some (m,x) <-> assembled check input m x.
Proof.
  split; [|apply assembly_complete]. intros hit.
  destruct (project_sections _ _ _ _ hit) as [context final].
  apply context_from_bytes in context.
  destruct context as (xs & tfs & fts & fs & defs & ins & gs & framed &
    inputs & types & sigs & decls & declarations_ok & gathered_ok & layout & body & more).
  exists xs,tfs,fts,defs. split; [assumption|]. split; [assumption|]. split; [assumption|].
  split; [assumption|]. split; [rewrite <- declarations_ok; now apply gathered|].
  split; [assumption|]. split; [assumption|]. split; [assumption|].
  apply final, container_exact. now exists xs.
Qed.

(* For one decoded module the same WasmCert witness works both ways,
   including when the translated function checker rejects the bodies. *)
Theorem from_bytes check input m x :
  assembled check input m x ->
  decode check (bytes input) = Some (m,x) /\
  exists tfs fs gs fts defs ins es ds outs,
    let wasm := build m tfs fs gs es ds x in
    let valid := seq.all (validate tfs fs gs (imported m) (tabs m) (mems m) fts) defs in
    signatures m = map I.tags_of tfs /\ I.declarations fs fts = declarations m /\
    gather_m_f_types tfs fs = Some fts /\ module_imports_typer tfs (imported m) = Some ins /\
    bodies m = map flatten defs /\ Forall2 same_function defs fs /\
    Forall2 (ModuleContext.corresponds (ext_t_globs ins)) (variables m) gs /\
    Forall2 (element_match (ext_t_globs ins)) (elements x) es /\
    Forall2 (data_match (ext_t_globs ins)) (data x) ds /\
    NoDup (map modexp_name (map export_of (labels x))) /\
    (valid = true <-> exists inputs outputs, module_typing wasm inputs outputs) /\
    (forall inputs outputs, module_typing wasm inputs outputs -> inputs = ins /\ outputs = outs).
Proof.
  intros assembly. apply assembly_complete in assembly. split; [assumption|].
  apply module_validation in assembly.
  destruct assembly as (tfs & fs & gs & fts & defs & ins & es & ds & outs &
    ts & decls & funcs & imports & code & paired & glob & elem & dat & unique & checked).
  exists tfs,fs,gs,fts,defs,ins,es,ds,outs. do 10 (split; [assumption|]).
  now apply validation_exact.
Qed.

Print Assumptions checker_iff.
Print Assumptions from_bytes.
