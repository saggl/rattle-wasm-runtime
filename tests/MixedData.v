(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia NArith.
From Wasm Require Import datatypes operations instantiation_spec instantiation_func
  typing_inversion interpreter_func.
From Proof Require Import IndexDecoding FunctionBridge BodyStream ContextDecoding HostExecution
  MeteredCalls EntryExecution CallExecution ModuleExecution.
From Proof Require LinkedExecution LinkedStartup MixedCalls MixedExecution CapabilitySafety
  RuntimeImports Initialization StateAccess BindingSafety LinkedMetadata.
Import ListNotations interpreter_func.EmptyHost.
Module I := Initialization.
Module R := RuntimeImports.
Module A := ImportResolution.ResourceAddresses.
Module D := LinkedMetadata.
Module C := CapabilitySafety.
Module L := LinkedExecution.
Module E := StoreEffects.
Module P := SegmentPlacement.
Module W := StoreViews.
Module V := ModuleValidation.
Module G := GlobalValues.
Local Opaque Nat.pow Nat.div Nat.modulo.

(* A successful data placement supplies actual bytes for the WasmCert
   memory. The splice order matters for overlapping segments. *)
Definition bytes_of m := map P.octet (P.contents m).
Definition image m mem := LinkedStores.memory_agrees (StateAccess.image m) (bytes_of mem).
Definition limit m mem :=
  MemoryWrites.memory_info mem = (Integers.Byte.zero,mem_max_opt mem) /\
  E.maximum m = StateAccess.cap (mem_max_opt mem).

Lemma materialize gs parts ds refs old size items :
  Forall2 (V.data_match gs) parts ds ->
  P.place OffsetEvaluation.value refs old size true parts = Some items ->
  forall bs, exists result, map P.octet result = P.initialize (map P.octet bs) items.
Proof.
  intros matched. revert items.
  induction matched as [|[[[i op] raw] ys] d parts ds (code & _ & _ & same & _) more ih];
    intros items; [intros [= <-] bs; now exists bs|].
  cbn [P.place fst snd]. unfold cond.
  destruct (OffsetEvaluation.value _ _ _ _); [|discriminate].
  destruct (orb _ _); [discriminate|].
  destruct (P.place _ _ _ _ _ _) as [writes|] eqn:placed; [|discriminate].
  intros [= <-] bs. cbn [P.initialize fst snd].
  match goal with |- context [P.splice _ ?off _] =>
    destruct (ih _ eq_refl (P.splice bs off (map bytes.compcert_byte_of_byte (unpack ys)))) as [result hit]
  end.
  exists result. rewrite hit. unfold P.splice.
  rewrite !map_app,firstn_map,skipn_map,P.octets,same.
  apply (f_equal (@length nat)) in same. unfold IndexDecoding.bytes in same. rewrite map_length in same. now rewrite map_length,same.
Qed.

Lemma placed gs parts ds refs old m mem next :
  Forall2 (V.data_match gs) parts ds -> image m mem ->
  I.image m refs old parts = Some next ->
  exists after, image next after /\ MemoryWrites.memory_info after = MemoryWrites.memory_info mem /\
    fst next = fst m.
Proof.
  intros matched [len [bound [same zero]]]. unfold I.image.
  destruct (P.place _ _ _ _ _ _) as [writes|] eqn:made; [|discriminate].
  intros [= <-]. destruct (materialize _ _ _ _ _ _ _ matched made (P.contents mem)) as [bs data].
  pose proof (W.prepared _ _ _ _ _ _ _ made) as fits.
  change (Forall (W.fits (fst (StateAccess.image m))) writes) in fits.
  destruct (W.committed (snd m) (bytes_of mem) writes ltac:(now rewrite <- len) ltac:(now rewrite <- len) same)
    as [size paired].
  exists (Build_memory (memory_list.Build_memory_list (memory_list.ml_init (mem_data mem)) bs)
    (mem_max_opt mem)).
  split; [|split; [reflexivity|now destruct m as [[n k] p]]].
  unfold image,bytes_of,LinkedStores.memory_agrees. cbn [P.contents mem_data memory_list.ml_data].
  rewrite data. split; [now rewrite <- size in len|]. split; [exact bound|]. split; [exact paired|].
  exact (LinkedStores.committed_tail _ _ _ bound zero fits).
Qed.

Lemma fresh lo hi :
  lo <= I.ceiling hi -> I.ceiling hi <= 65536 ->
  let mem := mem_mk (Build_limits (N.of_nat lo) (option_map N.of_nat hi)) in
  image (lo,I.ceiling hi,[]) mem /\ limit (lo,I.ceiling hi,[]) mem.
Proof.
  intros low high mem. split.
  - unfold image,bytes_of,mem. rewrite P.zero_memory,Nat2N.id.
    unfold LinkedStores.memory_agrees,StateAccess.image,E.count.
    cbn [fst snd]. rewrite Nat.mul_comm. split; [now rewrite repeat_length|].
    split; [apply LinkedStores.size_bound; lia|]. split; intros j inside; try rewrite nth_repeat;
      unfold W.read_byte,W.get_or; destruct (j / 65536),(j mod 65536); reflexivity.
  - split; [reflexivity|]. destruct hi; [|reflexivity].
    change (n = N.to_nat (N.of_nat n)). now rewrite Nat2N.id.
Qed.

Definition images ms ws := Forall2 LinkedStores.memory_agrees
  (map StateAccess.image ms) (map bytes_of ws).
Definition capacities (ms : list linear) ws :=
  Forall2 D.fits (map fst ms) (MemoryWrites.limits ws).
Definition addressed ws (ref : option A.memory_ref) :=
  match ref with
  | None => True
  | Some (i,hi) => nth_error (MemoryWrites.limits ws) i = Some (Integers.Byte.zero,option_map N.of_nat hi)
  end.

Lemma replace ms ws i m next refs old parts gs ds :
  Forall2 (V.data_match gs) parts ds ->
  nth_error ms i = Some m -> I.image m refs old parts = Some next ->
  images ms ws -> capacities ms ws ->
  exists after, images (W.set ms i next) after /\ capacities (W.set ms i next) after /\
    MemoryWrites.limits after = MemoryWrites.limits ws.
Proof.
  intros matched. revert ws i. induction ms as [|x xs ih]; intros [|y ys] [|i] found made view bounds;
    try discriminate; inversion view as [|? ? ? ? pair rest]; subst;
    inversion bounds as [|? ? ? ? cap more]; subst.
  - injection found as ->.
    destruct (placed _ _ _ _ _ _ _ _ matched pair made) as (mem & ok & kept & same).
    exists (mem :: ys). split; [now constructor|].
    unfold capacities,MemoryWrites.limits. cbn [map W.set]. rewrite same,kept. now split.
  - destruct (ih ys i found made rest more) as (after & good & fit & kept).
    exists (y :: after). split; [now constructor|]. split; [now constructor|].
    now unfold MemoryWrites.limits in *; cbn [map]; rewrite kept.
Qed.

Lemma allocate_memory ms ws ref decl refs old parts gs ds selected next :
  images ms ws -> capacities ms ws -> addressed ws ref -> I.bounds_ok decl ->
  Forall2 (V.data_match gs) parts ds ->
  A.memory I.image W.set ref decl ms refs old parts = Some (selected,next) ->
  exists after, images next after /\ capacities next after /\
    D.keeps (MemoryWrites.limits ws) (MemoryWrites.limits after) /\ addressed after selected.
Proof.
  intros view caps known bounds matched.
  destruct ref as [[i cap]|].
  - cbn [A.memory fst]. destruct (nth_error (A:=A.linear) ms i) as [m|] eqn:found; [|discriminate].
    destruct (I.image _ _ _ _) as [x|] eqn:made; [|discriminate].
    intros [= <- <-].
    destruct (replace ms ws _ _ _ _ _ _ _ _ matched found made view caps) as (after & data & ok & kept).
    exists after. split; [assumption|]. split; [assumption|].
    cbn [addressed]. rewrite kept. split; [now intros k v hit|exact known].
  - destruct decl as [[id|lo hi|lo hi|tag mut]|];
      try (destruct parts; [intros [= <- <-]; exists ws; split; [assumption|]; split; [assumption|];
        split; [now intros k v hit|exact I]|discriminate]).
    cbn [A.memory]. fold (I.ceiling hi).
    destruct (I.image _ _ _ _) as [x|] eqn:made; [|discriminate].
    intros [= <- <-]. destruct (bounds _ _ eq_refl) as [low high].
    destruct (fresh lo hi low high) as [empty [initial cap]].
    destruct (placed _ _ _ _ _ _ _ _ matched empty made) as (mem & written & info & same).
    rewrite initial in info.
    exists (ws ++ [mem]). split.
    + unfold images. rewrite !map_app. apply Forall2_app; [assumption|now constructor].
    + unfold capacities,addressed,MemoryWrites.limits. rewrite !map_app. cbn [map].
      rewrite info,same. split.
      * apply Forall2_app; [assumption|]. constructor; [|constructor].
        exact (conj low (conj high (conj eq_refl cap))).
      * split; [apply D.prefix|].
        pose proof (V.paired_length _ _ _ caps) as len. unfold MemoryWrites.limits in len.
        rewrite map_length in len. change (length (A:=A.linear) ms = length (map MemoryWrites.memory_info ws)) in len.
        now rewrite len,nth_error_app2,Nat.sub_diag by lia.
Qed.

(* Store addresses are shared across modules. Recover the declaration at
   each address, including immutable length globals supplied by hosts. *)
Definition type_of (r : A.global_ref) := global_type_of (snd (fst r)) (snd r).
Definition variable w r := nth_error (D.declared w) (A.slot r) = Some (type_of r).
Definition bound w b := Forall (variable w) (global_refs b) /\ addressed (s_mems w) (memory b).
Definition registered all w := forall m, In m all -> bound w (refs m).
Record paired_store all s w : Prop := {
  words : globals s = G.words w;
  buffers : images (memories s) (s_mems w);
  maxima : capacities (memories s) (s_mems w);
  bindings : registered all w
}.

Lemma extend w u b :
  D.keeps (D.declared w) (D.declared u) ->
  D.keeps (D.memory_limits w) (D.memory_limits u) ->
  bound w b -> bound u b.
Proof.
  intros keep limits [before addr]. split.
  - eapply Forall_impl; [|exact before]. intros r hit. now apply keep.
  - destruct (memory b) as [[i cap]|]; [now apply limits|exact I].
Qed.

Lemma import_one all ms ts w b item out ctx ty :
  registered all w -> bound w b ->
  module_import_typing ctx (imp_desc (import_of item)) ty = true ->
  R.bind_import all ms ts b item = Some out ->
  bound w out /\ map type_of (global_refs out) = map type_of (global_refs b) ++ ext_t_globs [ty].
Proof.
  intros previous before ok. destruct item as [[key name] desc]. unfold R.bind_import.
  cbn [fst snd]. destruct (Requests.provider _ _ _) as [i|]; [|discriminate].
  rewrite lookup. destruct (nth_error all i) as [m|] eqn:here; [|discriminate].
  destruct (previous m (nth_error_In _ _ here)) as [slots source].
  destruct desc as [idx|lo hi|lo hi|tag mut],ty; try discriminate;
    unfold cond; repeat match goal with
    | |- context [match ?r with Some _ => _ | None => _ end] => destruct r eqn:?; [|discriminate]
    end.
  1-3: match goal with |- context [if ?c then _ else _] => destruct c; [|discriminate] end;
    intros [= <-]; split; [split; first [apply before|assumption]|now rewrite app_nil_r].
  match goal with
  | |- context [if ?test then _ else _] => destruct test eqn:matches; [|discriminate]
  end.
  match goal with
  | hit : at_index (global_refs (refs m)) _ = Some ?g |- _ =>
      rewrite lookup in hit; apply nth_error_In in hit;
      pose proof (proj1 (Forall_forall _ _) slots _ hit) as known;
      destruct g as [[k x] mut']
  end.
  apply Bool.andb_true_iff in matches as [kind write]. apply Nat.eqb_eq in kind.
  cbn [fst snd] in kind,write. subst x. assert (mut' = mut) by (now destruct mut',mut).
  subst mut'. apply (ssrbool.elimT eqtype.eqP) in ok. subst.
  intros [= <-]. cbn [bound global_refs memory]. split.
  - split; [apply Forall_app; split; [apply before|now constructor]|apply before].
  - now rewrite map_app.
Qed.

Lemma imports all ms ts w b items out ctx ins :
  registered all w -> bound w b ->
  Forall2 (fun imp ty => module_import_typing ctx (imp_desc imp) ty = true) (map import_of items) ins ->
  R.resolve_imports all ms ts b items = Some out ->
  bound w out /\ map type_of (global_refs out) = map type_of (global_refs b) ++ ext_t_globs ins.
Proof.
  intros previous. revert b ins. induction items as [|item items ih]; intros b ins before pairs;
    inversion pairs as [|imp ty imps tys ok more]; subst.
  - intros [= <-]. now rewrite app_nil_r.
  - cbn [R.resolve_imports]. destruct (R.bind_import _ _ _ _ _) as [next|] eqn:added; [|discriminate].
    destruct (import_one _ _ _ _ _ _ _ _ _ previous before ok added) as [after first].
    intros made. destruct (ih _ _ after more made) as [last rest].
    split; [assumption|]. rewrite rest,first,<- app_assoc. now destruct ty.
Qed.

Lemma names w rs :
  Forall (variable w) rs -> D.names w (map A.slot rs) (map type_of rs).
Proof. intros ok. induction ok; now constructor. Qed.

Lemma local_types gs defs refs old n created values types :
  Forall2 (ModuleContext.corresponds types) defs gs ->
  A.globals OffsetEvaluation.value refs old n defs = Some (created,values) ->
  map type_of created = map modglob_type gs.
Proof.
  intros matched made.
  pose proof (D.local_info _ _ _ _ _ _ _ _ matched made) as info.
  apply (f_equal (map (fun p => global_type_of (fst p) (snd p)))) in info.
  rewrite !map_map in info. eapply eq_trans; [exact info|]. apply map_ext.
  intros [[[] []] body]; reflexivity.
Qed.

Lemma initialized C gs ts owner w :
  D.names w (inst_globs owner) (tc_global C) ->
  Forall2 (module_glob_typing C) gs ts ->
  exists vs, list_extra.those (seq.map (fun g => interp_get_v w owner (modglob_init g)) gs) = Some vs.
Proof.
  intros slots typed. rewrite <- list_extra.those_those0.
  induction typed as [|[[mut ty] body] t gs ts [const [same legal]] more [vs ih]]; [now exists []|].
  cbn [seq.map list_extra.those0 modglob_init] in *. rewrite ih.
  destruct (IP.const_exprs_impl _ _ _ const legal) as [e [-> single]].
  destruct e; try discriminate; [|now eexists].
  apply Get_global_typing in legal as (t' & hit & _).
  destruct (nth_error (tc_global C) i) as [g|] eqn:decl; [|discriminate].
  destruct (paired_right _ _ _ _ _ slots decl) as (k & addr & actual).
  unfold D.declared in actual. rewrite nth_error_map in actual.
  destruct (nth_error (s_globals w) k) as [v|] eqn:stored; [|discriminate].
  assert (sglob_val w owner i = Some (g_val v)) as read.
  change (@nth_error globaladdr (inst_globs owner) i = Some k) in addr.
  { unfold sglob_val,sglob,sglob_ind. rewrite addr. cbn [option_bind]. now rewrite stored. }
  exists (g_val v :: vs).
  assert (interp_get_v w owner [BI_get_global i] = Some (g_val v)) as value.
  { unfold interp_get_v,interpreter_ctx.Interpreter_ctx_extract.run_multi_step_raw,
      interpreter_ctx.run_multi_step_raw. cbn.
    generalize (@eq_refl _ (sglob_val w owner i)).
    generalize (sglob_val w owner i) at 2 3.
    intros [z|] got; [rewrite read in got; injection got as <-; reflexivity|congruence]. }
  now rewrite value.
Qed.

Lemma created_words gs vs :
  length vs = length gs ->
  map (fun g => G.word (g_val g)) (map I.created (combine gs vs)) = map G.word vs.
Proof.
  revert vs. induction gs as [|[t init] gs ih]; intros [|v vs] len; try discriminate; [reflexivity|].
  cbn [map I.created combine g_val]. injection len as eq. now rewrite (ih vs eq).
Qed.

Lemma variables_at w rs :
  D.names w (map A.slot rs) (map type_of rs) -> Forall (variable w) rs.
Proof.
  induction rs as [|x xs ih]; intros ok; [constructor|].
  inversion ok; subst. constructor; [assumption|auto].
Qed.

Lemma allocate_globals w ws b C gs ts defs fresh vals :
  bound w b -> map type_of (global_refs b) = tc_global C ->
  Forall2 (module_glob_typing C) gs ts ->
  Forall2 (ModuleContext.corresponds (tc_global C)) defs gs ->
  A.globals OffsetEvaluation.value (global_refs b) (G.words w) (length (G.words w)) defs =
    Some (fresh,vals) ->
  exists added,
    let u := Build_store_record [] [] ws (s_globals w ++ added) in
    G.words u = G.words w ++ vals /\ D.keeps (D.declared w) (D.declared u) /\
    Forall (variable u) (global_refs b ++ fresh) /\
    map type_of (global_refs b ++ fresh) = tc_global C ++ map modglob_type gs.
Proof.
  intros [vars _] types legal matched made.
  set (owner := Build_instance [] [] [] [] (map A.slot (global_refs b))).
  pose proof (names _ _ vars) as declared. rewrite types in declared.
  destruct (initialized _ _ _ owner _ declared legal) as [vs evaluated].
  pose proof (D.global_types C gs ts vs owner w declared legal evaluated) as locals.
  destruct (G.evaluate_all w owner (global_refs b) _ _ _ _ eq_refl matched evaluated [] (length (G.words w)))
    as [created hit].
  rewrite app_nil_r in hit.
  pose proof (local_types _ _ _ _ _ _ _ _ matched made) as tags.
  pose proof (A.fresh_globals _ _ _ _ _ _ _ made) as slots.
  unfold owner in hit. cbn [inst_globs] in hit.
  rewrite made in hit. injection hit as _ ->.
  assert (length vs = length gs) as len by (apply properties.those_length in evaluated;
    now rewrite seq.size_map in evaluated).
  exists (map I.created (combine gs vs)). intros u.
  assert (D.declared u = D.declared w ++ map modglob_type gs) as grew by
    (unfold D.declared,u; cbn [s_globals]; now rewrite map_app,locals).
  assert (map type_of (global_refs b ++ fresh) = tc_global C ++ map modglob_type gs) as new
    by (rewrite map_app; now apply f_equal2).
  split.
  - unfold G.words,u. cbn [s_globals]. now rewrite map_app,created_words.
  - split; [rewrite grew; apply D.prefix|]. split; [|exact new].
    apply variables_at. rewrite new,map_app.
    replace (map (A:=StoreEffects.global_ref) A.slot fresh) with (seq.iota (length (G.words w)) (length defs))
      by exact (eq_sym slots). rewrite (V.paired_length _ _ _ matched),<- (map_length modglob_type).
    unfold G.words. rewrite map_length. exact (D.appended_names _ _ _ _ _ grew declared).
Qed.

Theorem allocated all s w name source extra b out t input ts fs gs es ds fts defs ins outs :
  paired_store all s w -> I.bounds_ok (ModuleContext.memory source) ->
  representation input source extra ts fs gs es ds fts defs ins ->
  module_typing (V.build source ts fs gs es ds extra) ins outs ->
  R.imports all s (LinkedStores.Declaration name source extra) = Some b ->
  I.initialize (length all) b s source extra = Some (out,t) ->
  map type_of (global_refs out) = ext_t_globs ins ++ map modglob_type gs /\
  exists u, paired_store (all ++ [guest name source extra out]) t u.
Proof.
  intros [words view caps vars] bounds encoded typed resolved.
  destruct (fields _ _ _ _ _ _ _ _ _ _ _ encoded) as [xs layout].
  pose proof (SectionPayloads.imported_types _ _ _ _ _ _ _ _ _ layout) as imps.
  destruct (imports _ _ _ _ I.fresh _ _ _ _ vars (conj (Forall_nil _) I) imps resolved)
    as [known declared].
  change (map type_of (global_refs b) = ext_t_globs ins) in declared.
  destruct typed as (types & gts & _ & _ & _ & globals_ok & _).
  unfold I.initialize. rewrite words.
  destruct (A.globals _ _ _ _ _) as [[new vals]|] eqn:made; [|discriminate].
  destruct (I.entries _ _ _ _ _ _) as [writes|]; [|discriminate].
  destruct (A.memory _ _ _ _ _ _ _ _) as [[ref ms]|] eqn:placed; [|discriminate].
  intros [= <- <-].
  destruct (allocate_memory _ _ _ _ _ _ _ _ _ _ _ view caps (proj2 known) bounds
    (data_encoded _ _ _ _ _ _ _ _ _ _ _ encoded) placed)
    as (ws & images_ok & maxima_ok & kept & addr).
  match type of globals_ok with Forall2 (module_glob_typing ?ctx) _ _ =>
    destruct (allocate_globals _ ws _ ctx gs _ _ _ _ known declared globals_ok
      (globals_encoded _ _ _ _ _ _ _ _ _ _ _ encoded) made)
      as (added & values & prev & slots & types_ok)
  end.
  split; [exact types_ok|].
  exists (Build_store_record [] [] ws (s_globals w ++ added)).
  constructor; [symmetry; exact values|exact images_ok|exact maxima_ok|].
  intros m member. apply in_app_iff in member as [old|[<-|[]]].
  - exact (extend _ _ _ prev kept (vars _ old)).
  - exact (conj slots addr).
Qed.

Definition shape m owner gs (ms : list memory_type) :=
  inst_globs owner = map A.slot (global_refs (refs m)) /\
  gs = map type_of (global_refs (refs m)) /\
  inst_memory owner = match memory (refs m) with Some r => [fst r] | None => [] end /\
  (memory (refs m) = None -> ms = []).

Lemma links all s w m owner gs ms :
  paired_store all s w -> In m all -> shape m owner gs ms -> resources s w m owner gs ms.
Proof.
  intros [_ _ caps registered] member (indices & -> & mem & absent).
  destruct (registered m member) as [vars selected]. split.
  - intros j g hit. rewrite nth_error_map in hit.
    destruct (nth_error (A:=A.global_ref) (global_refs (refs m)) j) as [[[i tag] mut]|] eqn:found; [|discriminate].
    injection hit as <-. exists i,tag,mut. split; [exact found|]. split.
    + rewrite indices,nth_error_map,found. reflexivity.
    + exact (proj1 (Forall_forall _ _) vars _ (nth_error_In _ _ found)).
  - intros used. destruct (memory (refs m)) as [[i cap]|]; [|contradiction (used (absent eq_refl))].
    cbn [addressed] in selected.
    destruct (paired_right _ _ _ _ _ caps selected) as (header & hit & _ & _ & _ & max).
    exists i,(option_map N.of_nat cap),cap. rewrite mem. split; [reflexivity|].
    split; [reflexivity|]. split; [|exact selected].
    rewrite D.caps,nth_error_map,hit. exact (f_equal (@Some _) max).
Qed.

Lemma retained all s w t u :
  paired_store all s w -> E.protects s t ->
  MemoryExecution.layout u = MemoryExecution.layout w ->
  StateAccess.agrees t u -> paired_store all t u.
Proof.
  intros [_ _ caps registered] safe fixed (bs & hs & words & view & _).
  assert (D.memory_limits u = D.memory_limits w) as limits by
    exact (f_equal MemoryExecution.memory_limits fixed).
  assert (D.declared u = D.declared w) as decl by exact (f_equal MemoryExecution.declarations fixed).
  constructor; [exact words|exact view| |].
  - change (Forall2 D.fits (map fst (memories t)) (D.memory_limits u)).
    rewrite limits. exact (D.resized _ _ _ (E.sound _ _ safe) (E.ceilings _ _ safe) caps).
  - intros m member. apply (extend w); [rewrite decl|rewrite limits|apply registered; assumption];
      now intros k x hit.
Qed.

Lemma input all s w key data :
  paired_store all s w -> length data <= 4294967295 ->
  let m := LinkedStartup.input_instance key data (length (globals s)) in
  let t := shared (memories s) (pages_left s) (globals s ++ [length data]) (entries s) (output s) in
  exists u, paired_store (all ++ [m]) t u.
Proof.
  intros [same view caps known] fits m t.
  destruct (MixedExecution.i32 _ (Nat.le_lt_trans _ _ _ fits MixedExecution.buffer_limit)) as [i word].
  set (g := Build_global MUT_immut (VAL_int32 i)).
  set (u := Build_store_record (host_function:=eqtype.Equality.sort host_function_eqType) [] [] (s_mems w) (s_globals w ++ [g])).
  assert (D.declared u = D.declared w ++ [MemoryExecution.declaration g]) as grew by
    (unfold D.declared,u; cbn [s_globals]; now rewrite map_app).
  exists u. constructor; [|exact view|exact caps|].
  - unfold t,G.words,u. cbn [globals s_globals]. rewrite map_app,same,<- word. reflexivity.
  - intros obj member. apply in_app_iff in member as [old|[<-|[]]].
    + apply (extend w); [rewrite grew; apply D.prefix|now intros k x hit|now apply known].
    + split; [|exact I]. constructor; [|constructor].
      unfold variable,m. cbn [A.slot fst]. rewrite grew,same.
      unfold D.declared,G.words. rewrite map_length,nth_error_app2,map_length by (rewrite map_length; lia).
      now rewrite Nat.sub_diag.
Qed.

Lemma output_added all s w key cap :
  paired_store all s w ->
  paired_store (all ++ [LinkedStartup.output_instance key])
    (shared (memories s) (pages_left s) (globals s) (entries s) (Some (cap,[]))) w.
Proof.
  intros [same view caps known]. constructor; [exact same|exact view|exact caps|].
  intros m member. apply in_app_iff in member as [old|[<-|[]]]; [now apply known|].
  split; [constructor|exact I].
Qed.
