(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith NArith Lia.
From Wasm Require Import datatypes operations typing typing_inversion instantiation_spec
  instantiation_func interpreter_func interp_instantiate_sound.
From Proof Require Import IndexDecoding FunctionBridge BodyStream ContextDecoding
  HostExecution MeteredCalls EntryExecution CallExecution LinkedExecution.
From Proof Require Initialization Instantiation GlobalValues MemoryExecution MemoryWrites
  RuntimeImports LinkedAllocation StateAccess StoreEffects.
Import ListNotations interpreter_func.EmptyHost.
Module I := Initialization.
Module B := RuntimeImports.
Module A := ImportResolution.ResourceAddresses.
Module IP := instantiation_properties.
Local Opaque Nat.pow Nat.div Nat.modulo.

(* The store records a global's value and mutability, not its declared
   type. Recover the declaration even when the initializer reads an
   immutable global imported from a different module. *)
Definition declared (s : store_record) := map MemoryExecution.declaration (s_globals s).
Definition names (s : store_record) indices ts :=
  Forall2 (fun k g => nth_error (declared s) k = Some g) indices ts.

Lemma external_globals (s : store_record) vs ins :
  seq.all2 (external_type_checker s) vs ins = true ->
  names s (GlobalValues.imports vs) (ext_t_globs ins).
Proof.
  revert ins. induction vs as [|[[i]|[i]|[i]|[i]] vs ih];
    intros [|[tf|t|mem|[mut ty]] ins] checked; try discriminate; try constructor.
  all: apply Bool.andb_true_iff in checked as [head tail]; try discriminate; try exact (ih _ tail).
  apply Bool.andb_true_iff in head as [_ good].
  destruct (nth_error (s_globals s) i) as [g|] eqn:hit; [|discriminate].
  apply Bool.andb_true_iff in good as [same types].
  apply (ssrbool.elimT eqtype.eqP) in same,types.
  cbn [tg_t tg_mut] in same,types. subst mut ty.
  unfold declared. now rewrite nth_error_map,hit.
Qed.

Lemma read_type (s : store_record) owner gs i val t :
  names s (inst_globs owner) gs ->
  option_map tg_t (nth_error gs i) = Some t ->
  sglob_val s owner i = Some val -> typeof val = t.
Proof.
  intros named found. destruct (nth_error gs i) as [ty|] eqn:hit; [|discriminate].
  destruct (ModuleExecution.paired_right _ _ _ _ _ named hit) as (k & slot & good).
  unfold declared in good. rewrite nth_error_map in good.
  change (@nth_error globaladdr (inst_globs owner) i = Some k) in slot.
  unfold sglob_val,sglob,sglob_ind. rewrite slot. cbn [option_bind].
  destruct (nth_error (s_globals s) k) as [g|]; [|discriminate].
  injection good as <-. injection found as <-. now intros [= <-].
Qed.

Lemma global_types C gs ts vs owner (s : store_record) :
  names s (inst_globs owner) (tc_global C) ->
  Forall2 (module_glob_typing C) gs ts ->
  list_extra.those (seq.map (fun g => interp_get_v s owner (modglob_init g)) gs) = Some vs ->
  map MemoryExecution.declaration (map I.created (combine gs vs)) = map modglob_type gs.
Proof.
  intros names typed. rewrite <- list_extra.those_those0. revert vs.
  induction typed as [|[[mut ty] body] t gs ts [const [-> legal]] more ih];
    intros vs runs; [reflexivity|].
  cbn [seq.map list_extra.those0 modglob_init] in runs.
  destruct (interp_get_v _ _ _) as [v|] eqn:got; [|discriminate].
  destruct (list_extra.those0 _) as [values|] eqn:rest; [|discriminate].
  injection runs as <-. cbn [combine map I.created MemoryExecution.declaration modglob_type tg_mut].
  rewrite (ih values eq_refl).
  destruct (IP.const_exprs_impl _ _ _ const legal) as [e [-> single]].
  destruct e; try discriminate.
  - apply interp_get_v_sglob in got.
    apply Get_global_typing in legal as (t & hit & types & _).
    cbn [tg_t seq.cat] in types. injection types as ->.
    now rewrite <- (read_type _ _ _ _ _ _ names hit got).
  - change (Some v0 = Some v) in got. injection got as <-.
    apply BI_const_typing in legal. cbn [tg_t seq.cat] in legal. injection legal as ->. reflexivity.
Qed.

(* Segment placement may replace a shared slot, but the limit of every
   previously allocated memory and table stays attached to its address. *)
Definition keeps {T : Type} (xs ys : list T) :=
  forall k x, nth_error xs k = Some x -> nth_error ys k = Some x.

Lemma trans {T} (xs ys zs : list T) : keeps xs ys -> keeps ys zs -> keeps xs zs.
Proof. unfold keeps. auto. Qed.

Lemma replace {T U} (f : T -> U) xs i next default :
  f next = f (nth i xs default) ->
  keeps (map f xs) (map f (seq.set_nth next xs i next)).
Proof.
  unfold keeps. revert i. induction xs as [|x xs ih]; intros [|i] same [|k] y hit;
    try discriminate; try exact hit.
  - cbn [map seq.set_nth nth_error] in hit |- *. now rewrite same.
  - exact (ih i same k y hit).
Qed.

Definition table_limits (s : store_record) := map table_max_opt (s_tables s).
Definition memory_limits (s : store_record) := MemoryWrites.limits (s_mems s).
Definition limit (m : memory_type) := (Integers.Byte.zero,lim_max m).
Definition maximum tab := lim_max (tt_limits (modtab_type tab)).

Lemma unchanged_tables owner offsets es (s : store_record) :
  keeps (table_limits s) (table_limits (init_tabs host_function_eqType s owner offsets es)).
Proof.
  unfold init_tabs. generalize (combine offsets es). clear offsets es.
  intros parts. revert s. induction parts as [|[off part] parts ih]; intros s.
  - now intros k x hit.
  - cbn [fold_left]. eapply trans; [|apply ih].
    unfold init_tab,table_limits.
    destruct (nth _ _ _) as [xs cap] eqn:old.
    cbn [s_tables]. apply (replace _ _ _ _ dummy_table). now rewrite old.
Qed.

Lemma unchanged_memories owner offsets ds (s : store_record) :
  keeps (memory_limits s) (memory_limits (init_mems host_function_eqType s owner offsets ds)).
Proof.
  unfold init_mems. generalize (combine offsets ds). clear offsets ds.
  intros parts. revert s. induction parts as [|[off part] parts ih]; intros s.
  - now intros k x hit.
  - cbn [fold_left]. eapply trans; [|apply ih].
    unfold init_mem,memory_limits,MemoryWrites.limits. cbn [s_mems].
    apply (replace _ _ _ _ dummy_mem). reflexivity.
Qed.

Lemma allocated (s : store_record) m vs values next inst exps :
  length values = length (mod_globals m) ->
  interp_alloc_module host_function_eqType s m vs values = (next,inst,exps) ->
  declared next =
    declared s ++ map MemoryExecution.declaration (map I.created (combine (mod_globals m) values)) /\
  memory_limits next = memory_limits s ++ map limit (mod_mems m) /\
  table_limits next = table_limits s ++ map maximum (mod_tables m).
Proof.
  intros len alloc. unfold interp_alloc_module in alloc.
  repeat match type of alloc with
    context [let '(_,_) := ?p in _] => destruct p eqn:?
  end.
  injection alloc as <- <- <-.
  match goal with
  | f : alloc_funcs _ _ _ _ = _, t : alloc_tabs _ _ _ = _,
    m : alloc_mems _ _ _ = _, g : alloc_globs _ _ _ _ = _ |- _ =>
    apply IP.alloc_func_gen_index in f as [_ [_ [tf [mf gf]]]];
    apply IP.alloc_tab_gen_index in t as [_ [tt [_ [mt gt]]]];
    apply IP.alloc_mem_gen_index in m as [_ [mm [_ [tm gm]]]];
    apply IP.alloc_glob_gen_index in g as [_ [gg [_ [tg mg]]]]; [|exact len]
  end.
  unfold declared,memory_limits,MemoryWrites.limits,table_limits.
  rewrite gg, <- gm, <- gt, <- gf, <- mg, mm, <- mt, <- mf, <- tg, <- tm, tt, <- tf.
  rewrite !map_app, !map_map.
  split; [f_equal; apply map_ext; intros [[ty code] v]; reflexivity|].
  split; f_equal; apply map_ext.
  - intros [lo hi]. reflexivity.
  - intros [[[lo hi] k]]. reflexivity.
Qed.

Definition extends_store s wasm u :=
  declared u = declared s ++ map modglob_type (mod_globals wasm) /\
  keeps (memory_limits s ++ map limit (mod_mems wasm)) (memory_limits u) /\
  keeps (table_limits s ++ map maximum (mod_tables wasm)) (table_limits u).

Lemma initial_types s m vs ins outs values :
  module_typing m ins outs ->
  seq.all2 (external_type_checker s) vs ins = true ->
  Instantiation.initial_globals s m vs = Some values ->
  map MemoryExecution.declaration (map I.created (combine (mod_globals m) values)) =
    map modglob_type (mod_globals m).
Proof.
  destruct m. intros (fts & gts & _ & _ & _ & typed & _) checked got.
  eapply global_types; [|exact typed|exact got]. exact (external_globals _ _ _ checked).
Qed.

Theorem metadata s m vs ins outs u owner exports start :
  module_type_checker m = Some (ins,outs) -> module_typing m ins outs ->
  interp_instantiate s m vs = Some (u,owner,exports,start) ->
  extends_store s m u.
Proof.
  intros check typed. unfold interp_instantiate. rewrite check.
  destruct (seq.all2 (external_type_checker s) vs ins) eqn:checked; [|discriminate].
  match goal with |- context [list_extra.those ?l] =>
    change (list_extra.those l) with (Instantiation.initial_globals s m vs) end.
  destruct (Instantiation.initial_globals s m vs) as [values|] eqn:init; [|discriminate].
  destruct (interp_alloc_module _ s m vs values) as [[next local] exps] eqn:alloc.
  cbn beta iota zeta.
  destruct (list_extra.those (seq.map (fun e => interp_get_i32 next local (modelem_offset e))
    (mod_elem m))) as [eo|]; [|discriminate].
  destruct (list_extra.those (seq.map (fun d => interp_get_i32 next local (moddata_offset d))
    (mod_data m))) as [ds|]; [|discriminate].
  destruct (check_bounds_elem _ local next m eo &&
    check_bounds_data _ local next m ds)%bool; [|discriminate].
  intros [= <- <- <- <-].
  assert (length values = length (mod_globals m)) as len.
  { unfold Instantiation.initial_globals in init. apply properties.those_length in init.
    rewrite seq.size_map in init. symmetry. exact init. }
  destruct (allocated _ _ _ _ _ _ _ len alloc) as [globals [memories tables]].
  rewrite (initial_types _ _ _ _ _ _ typed checked init) in globals.
  unfold extends_store. split.
  - unfold declared.
    erewrite <- (proj2 (proj2 (IP.init_mems_preserve host_function_eqType _ _ _ _ _ eq_refl))).
    erewrite <- (proj2 (proj2 (IP.init_tabs_preserve host_function_eqType _ _ _ _ _ eq_refl))).
    exact globals.
  - split.
    + rewrite <- memories. eapply trans; [|apply unchanged_memories].
      unfold memory_limits.
      erewrite <- (proj1 (proj2 (IP.init_tabs_preserve host_function_eqType _ _ _ _ _ eq_refl))).
      now intros k x hit.
    + rewrite <- tables. unfold table_limits.
      erewrite <- (proj1 (proj2 (IP.init_mems_preserve host_function_eqType _ _ _ _ _ eq_refl))).
      apply unchanged_tables.
Qed.

Module P := LinkedAllocation.

Lemma kept {T} (xs ys zs : list T) : keeps (xs ++ ys) zs -> keeps xs zs.
Proof.
  intros all k x hit. apply all. rewrite nth_error_app1; [assumption|].
  apply nth_error_Some. congruence.
Qed.

Lemma prefix {T} (xs ys : list T) : keeps xs (xs ++ ys).
Proof. apply (kept _ ys). now intros i x hit. Qed.

Lemma table_at bases history s w i id size cap :
  L.agrees bases (StateAccess.view s history) w ->
  nth_error (map fst history) i = Some (id,size) ->
  nth_error (table_limits w) i = Some cap ->
  B.array w history i (Some (id,size,option_map N.to_nat cap)).
Proof.
  intros [_ [_ paired]] header limit.
  unfold table_limits in limit. rewrite nth_error_map in limit,header.
  destruct (nth_error (A:=(nat * nat * list StoreViews.entry_type)%type) history i) as [[[owner len] rows]|] eqn:stored; [|discriminate].
  destruct (nth_error (s_tables w) i) as [tab|] eqn:found; [|discriminate].
  injection header as -> ->. injection limit as <-.
  destruct (EntryExecution.paired _ _ _ _ _ paired stored) as (xs & at_i & length & _).
  unfold GlobalValues.tables in at_i. rewrite nth_error_map,found in at_i. injection at_i as <-.
  change (size = tab_size tab) in length. subst size. exists tab,id,rows. auto.
Qed.

Record grows w (history : list L.history) s u (later : list L.history) t : Prop := {
  variables_kept : keeps (declared w) (declared u);
  buffers_kept : keeps (memory_limits w) (memory_limits u);
  maxima_kept : keeps (map StoreEffects.maximum (memories s)) (map StoreEffects.maximum (memories t));
  arrays_kept : keeps (table_limits w) (table_limits u);
  identities_kept : keeps (map fst history) (map fst later)
}.

Lemma caps (ms : list linear) : map StoreEffects.maximum ms = map snd (map fst ms).
Proof. now rewrite map_map. Qed.

Lemma grows_after id r b s history next out t w wasm u pages :
  P.allocation id r b s history next out t ->
  extends_store w wasm u ->
  grows w history s u (L.histories next) (P.reserved t pages).
Proof.
  intros [_ _ memories tables _] [globals [buffers arrays]]. constructor.
  - rewrite globals. apply prefix.
  - eapply kept. exact buffers.
  - cbn [P.reserved HostExecution.memories]. rewrite !caps,memories,map_app. apply prefix.
  - eapply kept. exact arrays.
  - rewrite tables. apply prefix.
Qed.

Section Preservation.
Variables (w u : store_record) (history later : list L.history) (s t : store) (bases : list nat).
Hypothesis grew : grows w history s u later t.
Hypothesis paired : L.agrees bases (StateAccess.view t later) u.

Lemma keep_array k ref :
  B.array w history k ref -> B.array u later k ref.
Proof.
  intros (tab & id & rows & hit & identity & ->).
  eapply table_at; [exact paired| |].
  - apply (identities_kept _ _ _ _ _ _ grew). rewrite nth_error_map. exact (f_equal (option_map fst) identity).
  - apply (arrays_kept _ _ _ _ _ _ grew). unfold table_limits. now rewrite nth_error_map,hit.
Qed.

Lemma keep_buffer k ref :
  B.buffer w k ref -> B.buffer u k ref.
Proof.
  intros (mem & hit & ->).
  assert (nth_error (memory_limits u) k = Some (MemoryWrites.memory_info mem)) as same.
  { apply (buffers_kept _ _ _ _ _ _ grew). unfold memory_limits,MemoryWrites.limits.
    now rewrite nth_error_map,hit. }
  unfold memory_limits,MemoryWrites.limits in same. rewrite nth_error_map in same.
  destruct (nth_error (s_mems u) k) as [updated|] eqn:found; [|discriminate].
  exists updated. split; [exact found|]. unfold MemoryWrites.memory_info in same.
  now injection same as _ ->.
Qed.

Lemma keep_variable k ref :
  B.variable w k ref -> B.variable u k ref.
Proof.
  intros (g & hit & ->).
  assert (nth_error (declared u) k = Some (MemoryExecution.declaration g)) as same.
  { apply (variables_kept _ _ _ _ _ _ grew). unfold declared. now rewrite nth_error_map,hit. }
  unfold declared in same. rewrite nth_error_map in same.
  destruct (nth_error (s_globals u) k) as [updated|] eqn:found; [|discriminate].
  exists updated. split; [exact found|]. unfold MemoryExecution.declaration in same.
  now injection same as -> ->.
Qed.

Definition linked obj w h s :=
  ModuleExecution.resources s w (guest_instance obj) (owner obj) (LinkedExecution.global_types obj)
    (memory_types obj) /\
  P.table_bound w h (guest_instance obj) (owner obj).

Lemma preserve obj : linked obj w history s -> linked obj u later t.
Proof.
  intros [[vars mem] tab]. split.
  - split.
    + intros j g hit. destruct (vars _ _ hit) as (k & tag & mut & slot & addr & actual).
      exists k,tag,mut. split; [assumption|]. split; [assumption|].
      exact (variables_kept _ _ _ _ _ _ grew _ _ actual).
    + intros present. destruct (mem present) as (k & cap & max & ref & addr & high & limit).
      exists k,cap,max. split; [exact ref|]. split; [exact addr|]. split.
      * exact (maxima_kept _ _ _ _ _ _ grew _ _ high).
      * exact (buffers_kept _ _ _ _ _ _ grew _ _ limit).
  - unfold P.table_bound in *. destruct (inst_tab _); [exact tab|now apply keep_array].
Qed.

Lemma published env all :
  B.published w history env all -> B.published u later env all.
Proof.
  intros known scope member obj found.
  destruct (known _ member obj found) as [tables memories globals].
  constructor; intros i k hit.
  - now apply keep_array, (tables i).
  - now apply keep_buffer, (memories i).
  - exact (keep_variable _ _ (globals i k hit)).
Qed.

Lemma published_after env all m :
  B.directory env all -> B.published w history env all ->
  B.published u later env (all ++ [m]).
Proof.
  intros [pairs order] known scope member obj found.
  pose proof (in_map E.id _ _ member) as pos. rewrite order,in_seq in pos.
  rewrite lookup,nth_error_app1 in found by (rewrite <- (ModuleValidation.paired_length _ _ _ pairs); lia).
  exact (published _ _ known scope member obj ltac:(now rewrite lookup)).
Qed.
End Preservation.

Module X := TypingBridge.Indexed.

Definition info (r : A.global_ref) := (snd (fst r),snd r).

Lemma imported_info env d ts items ins r :
  Forall (well_formed UnicodeNames.utf8 (length ts)) items ->
  module_imports_typer ts (map import_of items) = Some ins ->
  E.bind env d items = Some r ->
  map info (L.global_refs r) = map X.global_info (ext_t_globs ins).
Proof.
  intros wf. unfold module_imports_typer. rewrite <- list_extra.those_those0.
  revert ins r. induction wf as [|[[src key] desc] items form more ih]; intros ins r.
  - now intros [= <-] [= <-].
  - cbn [map list_extra.those0 E.bind].
    destruct (module_import_typer _ _) as [t|] eqn:decl; [|discriminate].
    destruct (list_extra.those0 _) as [rest|]; [|discriminate].
    destruct (E.find_field _ _) as [[scope i]|]; [|discriminate].
    destruct (E.bind _ _ _) as [tail|]; [|discriminate].
    intros [= <-] [= <-]. specialize (ih rest tail eq_refl eq_refl).
    destruct form as (_ & _ & _ & _ & shape & _).
    destruct desc as [idx|lo hi|lo hi|tag mut]; cbn [import_of imp_desc convert module_import_typer] in decl.
    + destruct (ssrnat.leq _ _); [|discriminate].
      destruct (nth_error ts idx); [|discriminate]. injection decl as <-. exact ih.
    + destruct (module_tab_typing _); [|discriminate]. injection decl as <-. exact ih.
    + destruct (module_mem_typing _); [|discriminate]. injection decl as <-. exact ih.
    + injection decl as <-. destruct shape as [ty ->].
      cbn [E.install L.global_refs snd ext_t_globs seq.pmap ssrfun.Option.apply map].
      rewrite ih. unfold X.global_info,global_type_of. rewrite value_tag. now destruct mut.
Qed.

Lemma local_info gs defs refs old n created values types :
  Forall2 (ModuleContext.corresponds types) defs gs ->
  A.globals OffsetEvaluation.value refs old n defs = Some (created,values) ->
  map info created = map X.global_info (map modglob_type gs).
Proof.
  intros matching. revert refs n created values.
  induction matching as [|[[[tag mut] op] raw] g defs gs [_ [_ [metadata _]]] _ ih];
    intros refs n created values.
  - now intros [= <- _].
  - cbn [A.globals fst snd].
    destruct (OffsetEvaluation.value _ _ _ _); [|discriminate].
    destruct (A.globals _ _ _ _ _) as [[tail xs]|] eqn:hit; [|discriminate].
    intros [= <- _]. cbn [map]. now rewrite metadata,(ih _ _ _ _ hit).
Qed.

Lemma appended_names s u old ins gs :
  declared u = declared s ++ gs ->
  names s old ins ->
  names u (old ++ seq.iota (length (s_globals s)) (length gs)) (ins ++ gs).
Proof.
  intros grew prior. apply Forall2_app.
  - induction prior; constructor; [|assumption].
    rewrite grew. now apply prefix.
  - assert (forall earlier,
      declared u = earlier ++ gs -> names u (seq.iota (length earlier) (length gs)) gs) as fresh.
    { clear grew. induction gs as [|g gs ih]; intros earlier layout; [constructor|].
      cbn [length seq.iota]. constructor.
      + rewrite layout,nth_error_app2,Nat.sub_diag by lia. reflexivity.
      + specialize (ih (earlier ++ [g]) ltac:(now rewrite <- app_assoc)).
        rewrite app_length in ih. cbn [length] in ih. now rewrite Nat.add_1_r in ih. }
    specialize (fresh _ grew). unfold declared in fresh. now rewrite map_length in fresh.
Qed.

Lemma variables_at u indices types refs :
  names u indices types -> map A.slot refs = indices ->
  map info refs = map X.global_info types ->
  (forall j g, nth_error types j = Some g ->
    exists k tag mut, nth_error refs j = Some (k,tag,mut) /\
      nth_error indices j = Some k /\ nth_error (declared u) k = Some g) /\
  (forall j k, nth_error indices j = Some k ->
    B.variable u k (nth_error refs j)).
Proof.
  intros paired slots tags.
  assert (forall j k ty, nth_error indices j = Some k -> nth_error types j = Some ty ->
    exists tag mut, nth_error refs j = Some (k,tag,mut) /\ (tag,mut) = X.global_info ty) as slot.
  { intros j k ty index typed. rewrite <- slots,nth_error_map in index.
    apply (f_equal (fun xs => nth_error xs j)) in tags. cbn beta in tags.
    rewrite !nth_error_map,typed in tags.
    destruct (nth_error refs j) as [[[addr tag] mut]|]; [|discriminate].
    injection index as <-. exists tag,mut. split; [reflexivity|].
    change (Some (tag,mut) = Some (X.global_info ty)) in tags. congruence. }
  split.
  - intros j g found. destruct (ModuleExecution.paired_right _ _ _ _ _ paired found) as (k & index & good).
    destruct (slot _ _ _ index found) as (tag & mut & hit & _). now exists k,tag,mut.
  - intros j k index. destruct (EntryExecution.paired _ _ _ _ _ paired index) as (ty & typed & good).
    destruct (slot _ _ _ index typed) as (tag & mut & hit & same).
    unfold declared in good. rewrite nth_error_map in good.
    destruct (nth_error (s_globals u) k) as [g|] eqn:actual; [|discriminate].
    injection good as <-. exists g. split; [assumption|]. rewrite hit.
    destruct g as [[] v]; now injection same as -> ->.
Qed.

Lemma lengths bases s history w :
  L.agrees bases (StateAccess.view s history) w ->
  length (globals s) = length (s_globals w) /\
  length (memories s) = length (s_mems w) /\
  length history = length (s_tables w).
Proof.
  intros [words [mem tab]].
  apply ModuleValidation.paired_length in mem,tab.
  unfold GlobalValues.words in words. unfold GlobalValues.buffers in mem.
  unfold GlobalValues.tables in tab. cbn [StateAccess.view L.globals L.memories L.histories] in *.
  rewrite !map_length in mem. rewrite map_length in tab. now rewrite words,map_length.
Qed.

Lemma equal_length {T} (xs ys : list T) :
  keeps xs ys -> length xs = length ys -> xs = ys.
Proof.
  intros prior size. apply IP.list_eq. intros i.
  destruct (nth_error xs i) as [x|] eqn:hit; [now symmetry; apply prior|].
  apply nth_error_None in hit. symmetry. apply nth_error_None. lia.
Qed.

Definition fits (header : nat * nat) (info : Integers.Byte.int * option N) :=
  fst header <= snd header /\ snd header <= 65536 /\
  info = (Integers.Byte.zero,snd info) /\ snd header = StateAccess.cap (snd info).
Definition capacities s w := Forall2 fits (map fst (memories s)) (memory_limits w).

Lemma resized (ms old : list linear) limits :
  Forall StoreEffects.valid ms ->
  map StoreEffects.maximum ms = map StoreEffects.maximum old ->
  Forall2 fits (map fst old) limits ->
  Forall2 fits (map fst ms) limits.
Proof.
  intros valid. revert old limits.
  induction valid as [|m ms [_ [bound _]] valid ih]; intros [|x xs] limits same paired;
    try discriminate; [exact paired|].
  injection same as max rest. inversion paired as [|? info ? tail head more]; subst.
  constructor; [|exact (ih _ _ rest more)].
  destruct head as [_ [cap [init size]]]. split; [exact bound|].
  change (StoreEffects.maximum m <= 65536 /\ info = (Integers.Byte.zero,snd info) /\
      StoreEffects.maximum m = StateAccess.cap (snd info)).
  now rewrite max.
Qed.

Lemma fresh_capacity d :
  I.bounds_ok d ->
  Forall2 fits (P.headers d) (map limit (local_memories d)).
Proof.
  intros ok. destruct d as [[idx|lo hi|lo hi|tag mut]|]; try solve [constructor].
  constructor; [|constructor]. destruct (ok _ _ eq_refl) as [bound cap].
  split; [assumption|]. split; [assumption|]. split; [reflexivity|].
  destruct hi; [|reflexivity].
  cbn [I.ceiling StateAccess.cap limit limits_of lim_max snd option_map]. now rewrite Nat2N.id.
Qed.

Lemma capacities_after bases w s history id r b next out t u wasm pages :
  capacities s w -> extends_store w wasm u ->
  mod_mems wasm = ModuleValidation.mems (L.source (L.input r)) ->
  I.bounds_ok (ModuleContext.memory (L.source (L.input r))) ->
  P.allocation id r b s history next out t ->
  L.agrees bases next u ->
  capacities (P.reserved t pages) u.
Proof.
  intros prior [_ [retained _]] memories_match valid [_ projection header] after.
  rewrite memories_match in retained. unfold ModuleValidation.mems in retained.
  rewrite <- projection in after.
  pose proof (proj1 (proj2 (lengths _ _ _ _ after))) as size.
  unfold capacities. cbn [P.reserved memories]. rewrite header.
  pose proof (Forall2_app prior (fresh_capacity _ valid)) as paired.
  rewrite <- (equal_length _ _ retained); [exact paired|].
  refine (eq_trans (eq_sym (ModuleValidation.paired_length _ _ _ paired)) _). rewrite <- header.
  unfold memory_limits,MemoryWrites.limits. now rewrite !map_length.
Qed.

Lemma initial bases history s w :
  L.agrees bases (StateAccess.view s history) w ->
  capacities s w -> output s = None -> initial_stores s w true.
Proof.
  intros paired caps channel _. split; [now exists bases,history|]. split; [|congruence].
  refine (I.sparse_valid _ _ _ (proj1 (proj2 paired))).
  apply Forall_forall. intros mem member.
  destruct (In_nth_error _ _ member) as [i hit].
  assert (nth_error (map fst (memories s)) i = Some (fst mem)) as at_i by
    (rewrite nth_error_map; exact (f_equal (option_map fst) hit)).
  destruct (EntryExecution.paired _ _ _ _ _ caps at_i) as (info & _ & bound & high & _).
  now split.
Qed.

Lemma usable s w k ref :
  capacities s w -> B.buffer w k ref ->
  exists cap max, ref = Some (k,max) /\
    nth_error (map StoreEffects.maximum (memories s)) k = Some (StateAccess.cap cap) /\
    nth_error (memory_limits w) k = Some (Integers.Byte.zero,cap).
Proof.
  intros paired (mem & hit & ->).
  assert (nth_error (memory_limits w) k = Some (MemoryWrites.memory_info mem)) as actual by
    (unfold memory_limits,MemoryWrites.limits; now rewrite nth_error_map,hit).
  destruct (ModuleExecution.paired_right _ _ _ _ _ paired actual)
    as (header & found & _ & _ & zero & cap).
  exists (mem_max_opt mem),(option_map N.to_nat (mem_max_opt mem)).
  split; [reflexivity|]. split.
  - rewrite caps,nth_error_map,found. cbn [option_map]. f_equal. exact cap.
  - rewrite actual. f_equal. exact zero.
Qed.
