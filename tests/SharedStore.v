(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia.
From Wasm Require Import datatypes operations type_checker instantiation_spec instantiation_func
  instantiation_properties interp_instantiate_sound.
From Proof Require Import IndexDecoding FunctionBridge BodyStream CodeSection ContextDecoding
  ModuleContext ModuleValidation ImportResolution SegmentPlacement OffsetEvaluation
  Instantiation GlobalValues StoreViews.
Import ListNotations interpreter_func.EmptyHost.
Local Open Scope bool_scope.

(* Every imported global is already present before allocation. An offset
   cannot refer to this module's new globals, even though WasmCert evaluates
   it in the larger instance. *)
Lemma imported_globals s vs ins :
  seq.all2 (external_type_checker s) vs ins = true ->
  length (GlobalValues.imports vs) = length (ext_t_globs ins) /\
  Forall (fun a => a < length (words s)) (GlobalValues.imports vs).
Proof.
  intros check.
  assert (Forall2 (external_typing host_function_eqType s) vs ins) as typed.
  { eapply Forall2_all2_impl; [|exact check]. apply external_type_checker_sound. }
  clear check. unfold GlobalValues.imports, words. rewrite map_length.
  induction typed as [|v ty vs ins first _ [len bound]]; [split; constructor|].
  inversion first; subst; cbn [ext_globs ext_t_globs seq.pmap ssrfun.Option.apply map length] in *;
    split; try congruence; try assumption.
  constructor; [rewrite map_length; exact (ssrbool.elimT ssrnat.ltP H)|assumption].
Qed.

Lemma prefix_offset gs op raw code i rest :
  offset gs op raw code -> op = 35 -> read raw = Some (i,rest) -> i < length gs.
Proof.
  intros [same [_ [[[mut ty] init] [[_ [_ [_ [[instr [eq leaf]] passed]]]] _]]]] -> got.
  cbn [modglob_init] in eq. subst init.
  inversion leaf; subst.
  all: try match goal with
    | H : access_at _ _ |- _ => apply row_range in H; lia
    | H : numeric _ _ |- _ => apply row_range in H; lia
    end.
  match goal with H : row _ _ _ _ |- _ =>
    destruct H as [?|[?|[?|[pair|[?|[]]]]]]; try discriminate end.
  inversion pair; subst. unfold field_at in H. rewrite same, got in H. injection H as <- _.
  cbn [module_glob_type_checker initial_context const_exprs seq.all const_expr
        b_e_type_checker fold_left check_single tc_global] in passed.
  destruct (ssrnat.leq (S i) (length gs)) eqn:test; [exact (ssrbool.elimT ssrnat.ltP test)|].
  discriminate.
Qed.

Lemma value_prefix gs op raw code refs extra old xs :
  length refs = length gs ->
  Forall (fun a => a < length old) (map R.slot refs) ->
  offset gs op raw code ->
  value (refs ++ extra) (old ++ xs) op raw = value refs old op raw.
Proof.
  intros len bound shape. unfold value, cond.
  destruct (eqb op 35) eqn:is_get; [|reflexivity]. apply Nat.eqb_eq in is_get.
  destruct (read raw) as [[i tail]|] eqn:got; [|reflexivity].
  unfold R.global_ref in *. rewrite List.nth_error_app1 by (rewrite len; eauto using prefix_offset).
  destruct (List.nth_error (A:=nat * nat * bool) refs i) as [[[a t] w]|] eqn:at_i; [|reflexivity].
  cbn [fst]. apply List.nth_error_app1. rewrite Forall_forall in bound. apply bound.
  exact (in_map R.slot _ _ (List.nth_error_In _ _ at_i)).
Qed.

Lemma prefix_resolved {A} gs refs extra old xs (rel : chunk -> A -> Prop) parts entries offs :
  length refs = length gs ->
  Forall (fun a => a < length old) (map R.slot refs) ->
  (forall i op raw ys entry, rel (i,op,raw,ys) entry -> exists code, offset gs op raw code) ->
  Forall2 rel parts entries ->
  Forall2 (resolved (value (refs ++ extra) (old ++ xs))) parts offs ->
  Forall2 (resolved (value refs old)) parts offs.
Proof.
  intros len bound proof matches. revert offs.
  induction matches as [|[[[i op] raw] ys] e rest es first _ ih]; intros offs hit;
    inversion hit as [|? ? ? ? head tail]; subst; constructor; [|now apply ih].
  destruct (proof _ _ _ _ _ first) as [code shape]. cbn [resolved] in *.
  rewrite (value_prefix _ _ _ _ _ _ _ _ len bound shape) in head. exact head.
Qed.

Lemma function_count s m vs ins values allocated inst exps :
  seq.all2 (external_type_checker s) vs ins = true ->
  interp_alloc_module host_function_eqType s m vs values = (allocated,inst,exps) ->
  length (inst_funcs inst) = length (ext_t_funcs ins) + length (mod_funcs m).
Proof.
  intros checked alloc. unfold interp_alloc_module in alloc.
  repeat match type of alloc with context [let '(_,_) := ?p in _] => destruct p end.
  inversion alloc. cbn [inst_funcs]. rewrite map_length, app_length, map_length.
  assert (Forall2 (external_typing host_function_eqType s) vs ins) as types.
  { eapply Forall2_all2_impl; [|exact checked]. apply external_type_checker_sound. }
  pose proof (proj1 (vt_imps_comp_len _ _ _ _ types)) as len.
  rewrite len. f_equal. apply seq.size_iota.
Qed.


Lemma element_indices s m vs ins outs values allocated inst exps parts :
  module_typing m ins outs ->
  seq.all2 (external_type_checker s) vs ins = true ->
  interp_alloc_module host_function_eqType s m vs values = (allocated,inst,exps) ->
  Forall2 (element_match (ext_t_globs ins)) parts (mod_elem m) ->
  Forall (fun p => Forall (fun i => i < length (inst_funcs inst)) (snd p)) parts.
Proof.
  intros typed checked alloc matched.
  pose proof (function_count _ _ _ _ _ _ _ _ checked alloc) as count.
  destruct m as [ts fs tabs mems globals es ds start imps outs']. cbn [module_typing] in typed.
  destruct typed as [fts [gts [functions [_ [_ [_ [elements _]]]]]]].
  apply paired_length in functions. cbn [mod_funcs] in count. rewrite count. cbn [mod_elem] in matched.
  clear alloc. revert elements. induction matched as [|[[[k op] raw] ids] e parts es [code [-> [_ ->]]] _ ih];
    intros elements; inversion elements as [|? ? good rest]; constructor; [|now apply ih].
  cbn [snd]. destruct good as [_ [_ [_ indices]]].
  rewrite Forall_forall. intros i member.
  change (forallb (fun '(Mk_funcidx j) => ssrnat.leq (S j) (length (ext_t_funcs ins ++ fts)))
    (map Mk_funcidx ids) = true) in indices. rewrite forallb_forall in indices.
  specialize (indices _ (in_map Mk_funcidx _ _ member)).
  cbn [tc_func_t] in indices.
  apply (ssrbool.elimT ssrnat.ltP) in indices. rewrite app_length in indices.
  cbn [mod_funcs]. lia.
Qed.

Lemma valid_entries parts offs (limit : nat) :
  length parts = length offs ->
  Forall (fun p => Forall (fun i => i < limit) (snd p)) parts ->
  Forall (fun p => Forall (fun i => i < limit) (snd p)) (writes parts offs).
Proof.
  revert offs. induction parts; intros [|x xs] count ok; try discriminate; [constructor|].
  inversion ok. constructor; [assumption|apply IHparts; [now injection count|assumption]].
Qed.

Definition memory_result refs old chunks inst (allocated final : store_record) :=
  forall a mem,
    nth_error (inst_memory inst) 0 = Some a ->
    nth_error (s_mems allocated) a = Some mem ->
    length (contents mem) <= 2 ^ 32 ->
    exists result placements,
      place value refs old (length (contents mem)) true chunks = Some placements /\
      nth_error (s_mems final) a = Some result /\
      mem_max_opt result = mem_max_opt mem /\
      length (contents result) = length (contents mem) /\
      forall pages, same_bytes pages (map octet (contents mem)) ->
        same_bytes (commit pages placements) (map octet (contents result)).

Definition table_result refs old parts inst (allocated final : store_record) :=
  forall a tab,
    nth_error (inst_tab inst) 0 = Some a ->
    nth_error (s_tables allocated) a = Some tab ->
    exists result placements,
      place value refs old (length (table_data tab)) false parts = Some placements /\
      nth_error (s_tables final) a = Some result /\
      table_max_opt result = table_max_opt tab /\
      forall bases id functions owner entries,
        functions_at bases id functions inst ->
        same_table bases owner entries (table_data tab) ->
        length (table_data result) = length (table_data tab) /\
        same_table bases owner (entries ++ map (segment id functions owner) placements)
          (table_data result).

Lemma initialized_size {A} (flat : list A) items :
  Forall (fits (length flat)) items -> length (initialize flat items) = length flat.
Proof.
  revert flat. induction items as [|[i payload] items ih]; intros flat all; [reflexivity|].
  inversion all as [|? ? bound tail]; subst. unfold fits in bound. cbn [fst snd] in bound.
  cbn [initialize fst snd]. rewrite ih, splice_size by (try assumption; now rewrite splice_size).
  reflexivity.
Qed.

(* Both results describe the same store, after table and memory writes. *)
Definition finish (s : store_record) inst m eo ds :=
  let t := init_tabs host_function_eqType s inst (map nat_of_int eo) (mod_elem m) in
  init_mems host_function_eqType t inst (map N_of_int ds) (mod_data m).

Theorem written s inst m gs parts chunks refs old eo ds :
  Forall2 (element_match gs) parts (mod_elem m) ->
  Forall2 (data_match gs) chunks (mod_data m) ->
  Forall2 (resolved (value refs old)) parts eo ->
  Forall2 (resolved (value refs old)) chunks ds ->
  Forall (fun p => Forall (fun i => i < length (inst_funcs inst)) (snd p)) parts ->
  check_bounds_elem host_function_eqType inst s m eo = true ->
  check_bounds_data host_function_eqType inst s m ds = true ->
  let final := finish s inst m eo ds in
  words final = words s /\
  memory_result refs old chunks inst s final /\
  table_result refs old parts inst s final.
Proof.
  intros em dm er dr valid eb db final.
  set (tabs := init_tabs host_function_eqType s inst (map nat_of_int eo) (mod_elem m)).
  destruct (init_tabs_preserve host_function_eqType s inst (map nat_of_int eo) (mod_elem m)
    tabs eq_refl) as [_ [mems g1]].
  destruct (init_mems_preserve host_function_eqType tabs inst (map N_of_int ds) (mod_data m)
    final eq_refl) as [_ [unchanged g2]].
  split; [unfold words; now rewrite g1, g2|]. split.
  - intros a mem index hit small.
    assert (memory_at s inst mem) as at_mem by (exists a; auto).
    pose proof (data_agree _ _ _ _ _ _ _ _ _ _ at_mem dm dr) as ok. rewrite db in ok.
    pose proof (prepared _ _ _ _ _ _ _ ok) as ranges.
    rewrite mems in hit.
    destruct (memory_writes _ _ _ _ _ _ index dm (paired_length _ _ _ dr) tabs mem hit)
      as [result [found [max bytes]]].
    exists result, (writes chunks ds). do 3 (split; [assumption|]).
    replace (length (contents mem)) with (length (map octet (contents mem))) in ranges, small
      by apply map_length.
    split.
    + pose proof (initialized_size _ _ ranges) as len.
      rewrite <- bytes, !map_length in len. exact len.
    + intros pages same. rewrite bytes. exact (proj2 (committed _ _ _ small ranges same)).
  - intros a tab index hit.
    assert (table_at s inst tab) as at_tab by (exists a; auto).
    pose proof (elements_agree _ _ _ _ _ _ _ _ _ _ at_tab em er) as ok. rewrite eb in ok.
    pose proof (prepared _ _ _ _ _ _ _ ok) as ranges.
    destruct (table_writes _ _ _ _ _ _ index em (paired_length _ _ _ er) s tab hit)
      as [result [found [max cells]]].
    exists result, (writes parts eo). rewrite <- unchanged, cells.
    do 3 (split; [assumption|]). intros bases id funcs owner entries related same.
    eapply table_committed; [exact related|exact ranges| |exact same].
    eapply valid_entries; [exact (paired_length _ _ _ er)|exact valid].
Qed.

(* In-range writes cannot extend the store. A later allocation can thus
   use the old resource count as the next address. *)
Definition same_except {A} selected (before after : list A) :=
  length after = length before /\
  forall j x, selected <> Some j ->
    nth_error before j = Some x -> nth_error after j = Some x.

Definition untouched (allocated final : store_record) inst :=
  same_except (nth_error (inst_memory inst) 0) (s_mems allocated) (s_mems final) /\
  same_except (nth_error (inst_tab inst) 0) (s_tables allocated) (s_tables final).

Lemma update_size {A} (xs : list A) i x y :
  i < length xs -> length (seq.set_nth x xs i y) = length xs.
Proof.
  revert i. induction xs; intros [|i] lt; try reflexivity; [inversion lt|inversion lt|].
  cbn [length seq.set_nth]. f_equal. apply IHxs. now apply Nat.succ_lt_mono.
Qed.

Lemma other_slot_existing {A} (xs : list A) i x y j z :
  i <> j -> nth_error xs j = Some z -> nth_error (seq.set_nth x xs i y) j = Some z.
Proof.
  revert i j. induction xs; intros [|i] [|j] ne inside; try discriminate;
    try congruence; try assumption. apply IHxs; [congruence|assumption].
Qed.

Lemma after_update {A} (xs ys : list A) i x y :
  i < length xs -> same_except (Some i) (seq.set_nth x xs i y) ys ->
  same_except (Some i) xs ys.
Proof.
  intros bound [size other]. split; [now rewrite size, update_size|].
  intros j z ne hit. apply other; [exact ne|].
  apply other_slot_existing; [congruence|exact hit].
Qed.

Lemma unrelated s inst m gs parts chunks eo ds :
  Forall2 (element_match gs) parts (mod_elem m) ->
  Forall2 (data_match gs) chunks (mod_data m) ->
  check_bounds_elem host_function_eqType inst s m eo = true ->
  check_bounds_data host_function_eqType inst s m ds = true ->
  untouched s (finish s inst m eo ds) inst.
Proof.
  intros em dm eb db.
  set (tabs := init_tabs host_function_eqType s inst (map nat_of_int eo) (mod_elem m)).
  destruct (init_tabs_preserve host_function_eqType s inst (map nat_of_int eo) (mod_elem m)
    tabs eq_refl) as [_ [mems _]].
  destruct (init_mems_preserve host_function_eqType tabs inst (map N_of_int ds) (mod_data m)
    (finish s inst m eo ds) eq_refl) as [_ [unchanged _]].
  split.
  - unfold finish. fold tabs. rewrite mems.
    unfold check_bounds_data in db. clear -db dm mems. clearbody tabs.
    assert (length (s_mems tabs) = length (s_mems s)) as len by now rewrite mems.
    clear mems. revert ds db tabs len.
    induction dm as [|[[[i op] raw] ys] d parts rest [code [-> [_ [_ [_ ->]]]]] _ ih];
      intros [|off offs] ok tabs len; try discriminate; [split; auto|].
    cbn [seq.all2 moddata_data] in ok. apply Bool.andb_true_iff in ok as [ok tail].
    destruct (nth_error (inst_memory inst) 0) as [a|] eqn:index; [|discriminate].
    assert (a < length (s_mems tabs)) as bound.
    { rewrite len. apply List.nth_error_Some. intros bad. now rewrite bad in ok. }
    specialize (ih offs tail (init_mem host_function_eqType tabs inst (N_of_int off)
      (Build_module_data (Mk_memidx 0) code (unpack ys)))).
    unfold init_mems in ih |- *. cbn [map combine fold_left].
    unfold init_mem in ih |- *. cbn [moddata_data s_mems] in ih |- *.
    rewrite (List.nth_error_nth (A:=datatypes.memaddr) _ _ 0 index) in ih |- *.
    eapply after_update; [exact bound|]. apply ih. now rewrite update_size.
  - rewrite <- unchanged. unfold tabs. unfold check_bounds_elem in eb.
    clear -eb em.
    enough (forall base, length (s_tables base) = length (s_tables s) ->
      same_except (nth_error (inst_tab inst) 0) (s_tables base)
        (s_tables (init_tabs host_function_eqType base inst (map nat_of_int eo) (mod_elem m))))
      by now apply H.
    revert eo eb.
    induction em as [|[[[i op] raw] ids] e parts rest [code [-> [_ ->]]] _ ih].
    + intros [|off offs] ok base len; try discriminate. split; auto.
    + intros [|off offs] ok base len; [discriminate|].
      cbn [seq.all2 modelem_table] in ok. apply Bool.andb_true_iff in ok as [ok tail].
      destruct (nth_error (inst_tab inst) 0) as [a|] eqn:index; [|discriminate].
      assert (a < length (s_tables base)) as bound.
      { rewrite len. apply List.nth_error_Some. intros bad. now rewrite bad in ok. }
      specialize (ih offs tail (init_tab host_function_eqType base inst (nat_of_int off)
        (Build_module_element (Mk_tableidx 0) code (map Mk_funcidx ids)))).
      unfold init_tabs in ih |- *. cbn [map combine fold_left].
      unfold init_tab in ih |- *. cbn [modelem_table] in ih |- *.
      rewrite (List.nth_error_nth (A:=datatypes.tableaddr) _ _ 0 index) in ih |- *.
      destruct (nth a (s_tables base) dummy_table). cbn [s_tables] in ih.
      eapply after_update; [exact bound|]. apply ih. now rewrite update_size.
Qed.

(* A nonempty segment list has a real destination, even when the
   first segment has an empty payload. *)
Definition destination {A} (parts : list chunk) selected (xs : list A) :=
  parts = [] \/ exists i x, selected = Some i /\ nth_error xs i = Some x.

Lemma destinations s inst m gs parts chunks eo ds :
  Forall2 (element_match gs) parts (mod_elem m) ->
  Forall2 (data_match gs) chunks (mod_data m) ->
  check_bounds_elem host_function_eqType inst s m eo = true ->
  check_bounds_data host_function_eqType inst s m ds = true ->
  destination chunks (nth_error (inst_memory inst) 0) (s_mems s) /\
  destination parts (nth_error (inst_tab inst) 0) (s_tables s).
Proof.
  unfold check_bounds_elem, check_bounds_data. intros em dm eb db. split.
  - destruct dm as [|[[[i op] raw] ys] d chunks rest [code [-> [_ [_ [_ ->]]]]]]; [now left|].
    destruct ds; [discriminate|]. cbn [seq.all2 moddata_data] in db. apply Bool.andb_true_iff in db as [ok _].
    cbn [moddata_data] in ok.
    destruct (nth_error (inst_memory inst) 0) as [a|]; [|discriminate].
    destruct (nth_error (s_mems s) a) eqn:hit; [right; eauto|discriminate].
  - destruct em as [|[[[i op] raw] ids] e parts rest [code [-> [_ ->]]]]; [now left|].
    destruct eo; [discriminate|]. cbn [seq.all2 modelem_table] in eb. apply Bool.andb_true_iff in eb as [ok _].
    cbn [modelem_table] in ok.
    destruct (nth_error (inst_tab inst) 0) as [a|]; [|discriminate].
    destruct (nth_error (s_tables s) a) eqn:hit; [right; eauto|discriminate].
Qed.

Definition effects s m vs defs parts chunks final inst exps :=
  exists values allocated,
    interp_alloc_module host_function_eqType s m vs values = (allocated,inst,exps) /\
    buffers allocated = buffers s ++ map initial_bytes (mod_mems m) /\
    tables allocated = tables s ++ map initial_slots (mod_tables m) /\
    untouched allocated final inst /\
    (destination chunks (nth_error (inst_memory inst) 0) (s_mems allocated) /\
     destination parts (nth_error (inst_tab inst) 0) (s_tables allocated)) /\
    (forall bases funcs, F.imports_at bases funcs vs ->
      functions_at (bases ++ [length (s_funcs s)]) (length bases) funcs inst) /\
    forall refs, map R.slot refs = GlobalValues.imports vs ->
      exists new xs,
        R.globals value refs (words s) (length (words s)) defs = Some (new,xs) /\
        map R.slot (refs ++ new) = inst_globs inst /\
        words final = words s ++ xs /\
        memory_result refs (words s) chunks inst allocated final /\
        table_result refs (words s) parts inst allocated final.

(* The offset expression sees the allocated global vector in WasmCert.
   Its encoding restricts every read to the original imported prefix. *)
Lemma resolved_offsets s vs ins allocated local refs extra xs m parts chunks eo ds :
  seq.all2 (external_type_checker s) vs ins = true ->
  map R.slot refs = GlobalValues.imports vs ->
  globals_match allocated local (refs ++ extra) (words s ++ xs) ->
  Forall2 (element_match (ext_t_globs ins)) parts (mod_elem m) ->
  Forall2 (data_match (ext_t_globs ins)) chunks (mod_data m) ->
  list_extra.those (seq.map (fun e => interp_get_i32 allocated local (modelem_offset e))
    (mod_elem m)) = Some eo ->
  list_extra.those (seq.map (fun d => interp_get_i32 allocated local (moddata_offset d))
    (mod_data m)) = Some ds ->
  Forall2 (resolved (value refs (words s))) parts eo /\
  Forall2 (resolved (value refs (words s))) chunks ds.
Proof.
  intros checked imported agree em dm el dat.
  destruct (imported_globals _ _ _ checked) as [count valid].
  rewrite <- imported in count, valid. rewrite map_length in count.
  assert (Forall2 (resolved (value refs (words s))) parts eo) as er.
  { eapply prefix_resolved with (extra:=extra) (xs:=xs);
      [exact count|exact valid| |exact em|].
    - intros i op raw ys e [code [_ [ok _]]]. eauto.
    - eapply evaluated_offsets with (expr_of:=modelem_offset) (gs:=ext_t_globs ins);
        [exact agree| |exact em|exact el].
      intros i op raw ys e [code [_ [ok ->]]]. exact ok. }
  assert (Forall2 (resolved (value refs (words s))) chunks ds) as dr.
  { eapply prefix_resolved with (extra:=extra) (xs:=xs);
      [exact count|exact valid| |exact dm|].
    - intros i op raw ys d [code [_ [ok _]]]. eauto.
    - eapply evaluated_offsets with (expr_of:=moddata_offset) (gs:=ext_t_globs ins);
        [exact agree| |exact dm|exact dat].
      intros i op raw ys d [code [_ [ok [_ [_ ->]]]]]. exact ok. }
  now split.
Qed.

Theorem successful s m vs ins outs defs parts chunks final inst exps start :
  module_type_checker m = Some (ins,outs) ->
  Forall2 (ModuleContext.corresponds (ext_t_globs ins)) defs (mod_globals m) ->
  Forall2 (element_match (ext_t_globs ins)) parts (mod_elem m) ->
  Forall2 (data_match (ext_t_globs ins)) chunks (mod_data m) ->
  interp_instantiate s m vs = Some (final,inst,exps,start) ->
  effects s m vs defs parts chunks final inst exps.
Proof.
  intros typed gm em dm. unfold interp_instantiate. rewrite typed.
  destruct (seq.all2 (external_type_checker s) vs ins) eqn:checked; [|discriminate].
  match goal with |- context [list_extra.those ?l] =>
    change (list_extra.those l) with (initial_globals s m vs) end.
  destruct (initial_globals s m vs) as [values|] eqn:init; [|discriminate].
  destruct (interp_alloc_module _ s m vs values) as [[allocated local] exports] eqn:alloc.
  cbn beta iota zeta.
  destruct (list_extra.those (seq.map (fun e => interp_get_i32 allocated local (modelem_offset e))
    (mod_elem m))) as [eo|] eqn:el; [|discriminate].
  destruct (list_extra.those (seq.map (fun d => interp_get_i32 allocated local (moddata_offset d))
    (mod_data m))) as [ds|] eqn:dat; [|discriminate].
  destruct (check_bounds_elem _ local allocated m eo &&
    check_bounds_data _ local allocated m ds) eqn:bounds; [|discriminate].
  apply Bool.andb_true_iff in bounds as [eb db].
  intros [= <- <- <- <-].
  assert (length values = length (mod_globals m)) as len.
  { unfold initial_globals in init. apply properties.those_length in init.
    rewrite seq.size_map in init. symmetry. exact init. }
  destruct (allocation _ _ _ _ _ _ _ len alloc) as [_ [mems tabs]].
  exists values, allocated. do 3 (split; [assumption|]).
  split; [eapply unrelated; eassumption|].
  split; [eapply destinations; eassumption|].
  split; [intros; eapply allocated_targets; eassumption|].
  intros refs imported.
  destruct (initialized_globals _ _ _ _ _ _ _ _ _ _ imported gm init alloc)
    as [extra [xs [globals [store [refs_ok agree]]]]].
  destruct (resolved_offsets _ _ _ _ _ _ _ _ _ _ _ _ _ checked imported agree em dm el dat)
    as [er dr].
  apply module_type_checker_sound in typed.
  pose proof (element_indices _ _ _ _ _ _ _ _ _ _ typed checked alloc em) as valid_ids.
  destruct (written _ _ _ _ _ _ _ _ _ _ em dm er dr valid_ids eb db) as [unchanged rest].
  exists extra,xs. do 2 (split; [assumption|]). split; [exact (eq_trans unchanged store)|exact rest].
Qed.

(* The very same witnesses that type the decoded module also establish
   the observable results of successful instantiation before startup. *)
Theorem linked_store check input m x :
  decode check (bytes input) = Some (m,x) ->
  exists ts fs gs fts defs es ds,
    let wasm := build m ts fs gs es ds x in
    let valid := seq.all (validate ts fs gs (imported m) (tabs m) (mems m) fts) defs in
    bodies m = map flatten defs /\ Forall2 same_function defs fs /\
    forall all s final inst exps start,
      by_name all s m wasm = Some (final,inst,exps,start) ->
      valid = true /\ exists vs,
        externals all s ts (linked m) = Some vs /\
        instantiate host_function_eqType host_instance s wasm vs (final,inst,exps,start) /\
        effects s wasm vs (variables m) (elements x) (data x) final inst exps.
Proof.
  intros ok. apply module_validation in ok.
  destruct ok as [ts [fs [gs [fts [defs [ins [es [ds [outs
    [_ [_ [_ [imports [code [functions [gm [em [dm [_ [_ typed]]]]]]]]]]]]]]]]]]]].
  exists ts,fs,gs,fts,defs,es,ds. intros wasm valid.
  do 2 (split; [assumption|]). intros all s final inst exps start.
  rewrite <- (link_agrees _ wasm _ _ _ imports typed). unfold link.
  fold valid. destruct valid eqn:pass; [|discriminate].
  change (mod_types wasm) with ts.
  destruct (externals all s ts (linked m)) as [vs|]; [|discriminate].
  intros done. split; [reflexivity|]. exists vs. split; [reflexivity|]. split.
  - now apply interp_instantiate_imp_instantiate.
  - destruct typed as [ty _]. unfold valid in pass. rewrite pass in ty.
    eapply successful; [exact ty|exact gm|exact em|exact dm|exact done].
Qed.

Print Assumptions linked_store.
