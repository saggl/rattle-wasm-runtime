(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia.
From Wasm Require Import datatypes operations instantiation_spec interpreter_func.
From Proof Require Import IndexDecoding FunctionBridge BodyStream ContextDecoding HostExecution
  MeteredCalls EntryExecution CallExecution ModuleExecution.
From Proof Require LinkedExecution LinkedStartup MixedCalls MixedExecution CombinedStore
  CapabilitySafety RuntimeImports Initialization StateAccess BindingSafety MixedTables MixedData MixedImports.
Import ListNotations interpreter_func.EmptyHost.
Module C := CapabilitySafety.
Module L := LinkedExecution.
Module M := MixedCalls.
Module S := LinkedStartup.
Module R := RuntimeImports.
Module D := MixedData.
Module T := MixedTables.
Module I := Initialization.
Local Notation tags := TypingBridge.Indexed.tags_of.
Local Opaque Nat.pow Nat.div Nat.modulo.

(* Recover the WasmCert function type of each selected import, including
   re-exports. MixedImports.exact characterizes the lookup separately. *)
Definition covers all (p : program) :=
  forall addr tf, signature all addr = Some (tags tf) -> exists a, p addr a tf.

Lemma imported_function all ms ts b item out ty :
  module_import_typing (Build_t_context ts [] [] [] [] [] [] None)
    (imp_desc (import_of item)) ty = true ->
  R.bind_import all ms (map tags ts) b item = Some out ->
  exists used, functions out = functions b ++ used /\
    Forall2 (fun addr tf => signature all addr = Some (tags tf)) used (ext_t_funcs [ty]).
Proof.
  destruct item as [[key name] [i|lo hi|lo hi|tag mut]],ty; try discriminate;
    intros valid; unfold R.bind_import; cbn [fst snd]; unfold cond.
  { apply Bool.andb_true_iff in valid as [_ exact].
    cbn [tc_types_t] in exact. rewrite nth_error_map.
    destruct (nth_error ts i) as [tf|]; [|discriminate].
    apply (ssrbool.elimT eqtype.eqP) in exact. subst. cbn [option_map].
    repeat match goal with
    | |- context [match ?e with Some _ => _ | None => _ end] => destruct e; [|discriminate]
    end.
    rewrite R.matches. destruct (MeteredCalls.matches _ _ _) eqn:ok; [|discriminate].
    intros [= <-]. eexists. split; [reflexivity|]. constructor; [|constructor].
    unfold MeteredCalls.matches in ok. destruct (signature _ _) as [[ps rs]|]; [|discriminate].
    rewrite Bool.andb_true_iff,!ModuleFraming.equal_exact in ok.
    cbn [fst snd] in ok. destruct ok as [-> ->]. now destruct tf. }
  all: repeat match goal with
    | |- context [match ?e with Some _ => _ | None => _ end] => destruct e; [|discriminate]
    | |- context [if ?e then _ else _] => destruct e; [|discriminate]
    end; intros [= <-]; exists []; split; [now rewrite app_nil_r|constructor].
Qed.

Lemma signatures all ms ts items ins b out :
  Forall2 (fun imp ty => module_import_typing (Build_t_context ts [] [] [] [] [] [] None)
    (imp_desc imp) ty = true) (map import_of items) ins ->
  R.resolve_imports all ms (map tags ts) b items = Some out ->
  exists used, functions out = functions b ++ used /\
    Forall2 (fun addr tf => signature all addr = Some (tags tf)) used (ext_t_funcs ins).
Proof.
  revert ins b. induction items as [|item items ih]; intros ins b pairs;
    inversion pairs as [|imp ty imps tys ok more]; subst.
  - intros [= <-]. exists []. split; [now rewrite app_nil_r|constructor].
  - cbn [R.resolve_imports]. destruct (R.bind_import _ _ _ _ _) as [next|] eqn:bound; [|discriminate].
    intros resolved. destruct (ih _ _ more resolved) as (later & rest & typed).
    destruct (imported_function _ _ _ _ _ _ _ ok bound) as (used & head & calls).
    exists (used ++ later). split; [now rewrite rest,head,app_assoc|].
    replace (ext_t_funcs (ty :: tys)) with (ext_t_funcs [ty] ++ ext_t_funcs tys) by now destruct ty.
    now apply Forall2_app.
Qed.

Lemma targets all p refs ins :
  covers all p ->
  Forall2 (fun addr tf => signature all addr = Some (tags tf)) refs (ext_t_funcs ins) ->
  exists vs, L.imported p refs vs ins.
Proof.
  intros complete pairs. unfold L.imported. revert pairs. generalize (ext_t_funcs ins).
  intros types known. induction known as [|addr tf refs types hit pairs ih].
  - exists []. repeat split. intros [|j] t bad; discriminate.
  - destruct ih as (vs & len & count & at_i).
    destruct (complete _ _ hit) as [a entry]. exists (MED_func (Mk_funcidx a) :: vs).
    split; [now cbn; f_equal|]. split; [now cbn; f_equal|].
    intros [|j] t found; [injection found as <-; now exists addr,a|exact (at_i j t found)].
Qed.

Definition typed m :=
  MixedImports.unique m /\
  forall j id sig, nth_error (funcs m) j = Some (id,sig) -> exists tf, sig = tags tf.

Lemma names all : Forall typed all -> Forall MixedImports.unique all.
Proof. apply Forall_impl. intros m [labels _]. exact labels. Qed.

(* Build closure slices in provider order. Passing the final number of
   native functions as a parameter keeps host addresses fixed even when
   guest modules are installed after the first host import. *)
Definition assembled all offset (fs : list function_closure) p objects :=
  forall later s w more q, s_funcs w = fs ++ more -> length (s_funcs w) = offset ->
    L.extends p q -> Forall (L.connected s w q) objects ->
    forall addr a tf, p addr a tf ->
      installed (all ++ later) s w q true true addr a tf \/
      M.external (all ++ later) w addr a tf.

Definition simple all obj :=
  let m := L.guest_instance obj in
  In m all /\ MixedExecution.handles m = [] /\
  inst_tab (L.owner obj) = match table (refs m) with Some t => [fst (fst t)] | None => [] end /\
  D.shape m (L.owner obj) (L.global_types obj) (L.memory_types obj).

Definition library all :=
  exists n, forall offset, exists fs p objects, length fs = n /\ covers all p /\ T.indexed all p /\
    assembled all offset fs p objects /\ Forall (simple all) objects.

Lemma initial : library [].
Proof.
  exists 0. intros offset. exists [],L.empty_program,[].
  split; [reflexivity|]. split.
  - intros [[|i] j] tf bad; discriminate.
  - split.
    + exists []. split; [reflexivity|intros addr a tf bad; contradiction].
    + split; [intros later s w more q _ _ _ _ addr a tf bad; contradiction|constructor].
Qed.

Lemma earlier all m objects :
  Forall (simple all) objects -> Forall (simple (all ++ [m])) objects.
Proof.
  apply Forall_impl. intros obj [member rest]. split; [now apply in_or_app; left|assumption].
Qed.

Lemma covers_more all m p q :
  covers all p -> L.extends p q ->
  (forall j id tf, nth_error (funcs m) j = Some (id,tags tf) ->
    exists a, q (length all,j) a tf) ->
  covers (all ++ [m]) q.
Proof.
  intros complete bigger new [i j] tf hit. unfold signature in hit. cbn [fst snd] in hit.
  destruct (nth_error (all ++ [m]) i) as [owner|] eqn:here; [|discriminate].
  destruct (nth_error (funcs owner) j) as [[id sig]|] eqn:decl; [|discriminate].
  injection hit as ->. apply C.newest in here as [prior|[-> <-]].
  - destruct (complete (i,j) tf) as [a entry]; [unfold signature; cbn [fst snd]; now rewrite prior,decl|].
    exists a. now apply bigger.
  - now apply (new _ id).
Qed.

Lemma same_type a b : tags a = tags b -> a = b.
Proof.
  destruct a,b. intros [= x y]. apply ImportResolution.tag_injective in x,y. now subst.
Qed.

Lemma host all m h :
  library all -> MixedExecution.handles m = [h] ->
  funcs m = [(0,tags (HostExecution.signature h))] ->
  library (all ++ [m]).
Proof.
  intros [n previous] handles only. exists n. intros offset.
  destruct (previous offset) as (fs & p & objects & size & complete & flat & known & simple_objects).
  set (slot := offset + MixedExecution.host_address all (length all)).
  set (q := fun addr a tf => p addr a tf \/
    (addr = (length all,0) /\ a = slot /\ tf = HostExecution.signature h)).
  exists fs,q,objects. split; [assumption|]. split.
  - apply (covers_more _ _ _ _ complete); [intros addr a tf entry; now left|].
    intros [|[|j]] id [ps rs] hit; rewrite only in hit; try discriminate.
    exists slot. right. split; [reflexivity|]. split; [reflexivity|].
    symmetry. apply same_type.
    apply (f_equal (option_map (@snd nat TypingBridge.Indexed.tags))) in hit.
    now apply (f_equal (fun x => match x with Some t => t | None => ([],[]) end)) in hit.
  - split.
    { apply (T.more _ _ _ _ slot flat).
      intros addr a tf [prev|(-> & -> & _)]; [now left|right; split; [reflexivity|now rewrite Nat.add_0_r]]. }
    split; [|now apply earlier].
    intros later s w more r stored count extend data addr a tf [old|(-> & -> & ->)].
    + rewrite <- app_assoc. eapply known; try eassumption.
      intros ref i t prev. apply extend. now left.
    + right. exists m,h,0. cbn [fst snd]. rewrite <- app_assoc. split.
      * now rewrite nth_error_app2,Nat.sub_diag by lia.
      * split; [now rewrite only|]. split; [assumption|]. split; [reflexivity|].
        split; [|reflexivity]. unfold slot,CombinedStore.offset,MixedExecution.host_address.
        now rewrite firstn_app,Nat.sub_diag,firstn_all,app_nil_r,count.
Qed.

Definition owner ts vs base count b :=
  Build_instance ts (addresses vs base count)
    (match table b with Some t => [fst (fst t)] | None => [] end)
    (match memory b with Some m => [fst m] | None => [] end)
    (map (fun slot => fst (fst slot)) (global_refs b)).

Definition loaded all s :=
  library all /\ T.valid all (entries s) /\ Forall typed all /\ exists w, D.paired_store all s w.

Definition startup_ok all id b extra := forall i,
  ModuleValidation.startup extra = Some i ->
  signature all (Requests.func_addr id (functions b) i) = Some (tags (Tf [] [])).

Lemma resolve all m ts fts imports i tf :
  Forall2 (fun addr ty => signature all addr = Some (tags ty)) (functions (refs m)) imports ->
  Forall2 (CodeSection.resolved ts) (funcs m) fts ->
  nth_error (imports ++ fts) i = Some tf ->
  signature (all ++ [m]) (Requests.func_addr (length all) (functions (refs m)) i) = Some (tags tf).
Proof.
  intros bound local hit. unfold Requests.func_addr. rewrite lookup.
  pose proof (ModuleValidation.paired_length _ _ _ bound) as len.
  destruct (lt_dec i (length imports)) as [early|late].
  - rewrite nth_error_app1 in hit by assumption.
    destruct (paired_right _ _ _ _ _ bound hit) as (addr & found & prev). rewrite found.
    unfold signature in *. destruct (nth_error all (fst addr)) as [obj|] eqn:decl; [|discriminate].
    now rewrite (T.prior _ _ _ m decl).
  - rewrite nth_error_app2 in hit by lia.
    destruct (paired_right _ _ _ _ _ local hit) as ([j sig] & found & _ & same).
    rewrite (proj2 (nth_error_None (functions (refs m)) i) ltac:(lia)),len.
    unfold signature. cbn [fst snd]. rewrite nth_error_app2,Nat.sub_diag by lia.
    cbn [nth_error]. rewrite found. exact (f_equal (@Some _) same).
Qed.

Lemma allocate all s d b out t :
  loaded all s ->
  BindingSafety.approved (LinkedStores.source d) (LinkedStores.sections d) ->
  R.imports all s d = Some b ->
  I.initialize (length all) b s (LinkedStores.source d) (LinkedStores.sections d) = Some (out,t) ->
  loaded (S.append all d out) t /\
  startup_ok (S.append all d out) (length all) out (LinkedStores.sections d).
Proof.
  destruct d as [name source extra]. cbn [LinkedStores.source LinkedStores.sections].
  intros ([n previous] & tables_ok & types_before & prior_store & data_before) valid.
  destruct (BindingSafety.decoded _ _ valid) as [raw decoded].
  destruct valid as (input & key & wasm & _ & ts & fs & gs & es & ds & fts & defs & ins & outs &
    encoded & -> & _ & _ & legal).
  intros bound init.
  pose proof (legal eq_refl) as typed.
  destruct (ModuleExecution.fields _ _ _ _ _ _ _ _ _ _ _ encoded) as [xs bytes_ok].
  pose proof (SectionPayloads.function_types _ _ _ _ _ _ _ _ _ bytes_ok) as declared.
  pose proof (SectionPayloads.imported_types _ _ _ _ _ _ _ _ _ bytes_ok) as imps.
  pose proof (I.function_count _ _ _ _ _ _ _ _ _ _ _ encoded) as count.
  cbn [LinkedStores.source LinkedStores.sections] in *.
  destruct (D.allocated all s prior_store name _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ data_before
    (I.decoded_bounds _ _ _ decoded) encoded typed bound init) as [declared_globals paired_data].
  pose proof bound as resolved. unfold R.imports in bound. cbn [LinkedStores.source] in bound.
  destruct (BindingSafety.imports _ _ _ _ _ _ _ _ imps bound) as [globals_len mem].
  rewrite (SectionPayloads.type_tags _ _ _ _ _ _ _ _ _ bytes_ok) in bound.
  destruct (signatures _ _ _ _ _ _ _ imps bound) as (used & refs_used & imports).
  change (functions b = used) in refs_used. rewrite <- refs_used in imports.
  destruct (T.initialized _ _ name _ _ _ _ _ _ _ _ _ _ _ tables_ok bytes_ok resolved imports init)
    as [refs_ok placed].
  rewrite <- refs_ok in imports.
  split.
  2: { pose proof (SectionPayloads.startup_bytes _ _ _ _ _ _ _ _ _ bytes_ok) as selected.
    unfold startup_ok. cbn [LinkedStores.sections].
    destruct selected as [|bs j field hit]; [discriminate|].
    intros i [= <-]. exact (resolve all (guest name source extra out) _ _ _ _ _ imports declared hit). }
  split.
  2: { split; [exact placed|]. split; [|exact paired_data].
    apply Forall_app. split; [assumption|]. constructor; [|constructor].
    split; [exact (SectionPayloads.export_names _ _ _ _ _ _ _ _ _ bytes_ok)|].
    intros j id sig hit.
    destruct (paired _ _ _ _ _ declared hit) as (tf & _ & _ & same). now exists tf. }
  destruct (functions_typed _ _ _ _ _ _ _ _ _ _ _ _ name out encoded typed)
    as [types_ok (ctx & sigs & decl & vars & mems & entries)].
  set (m := guest name source extra out) in *.
  change (library (all ++ [m])).
  exists (n + length fs). intros offset.
  destruct (previous offset) as (prior & p & objects & size & complete & flat & known & simple_objects).
  destruct (targets _ _ _ _ complete imports) as [vs mapped].
  set (inst := owner ts vs (length prior) (length fs) out).
  set (new := map (fun fn => IP.gen_func_instance host_function_eqType fn inst) fs).
  set (q := L.grow p (length all) (length prior) fts).
  set (obj := L.Interface m inst (tc_global ctx) (tc_memory ctx)).
  exists (prior ++ new),q,(objects ++ [obj]). split.
  { unfold new. now rewrite app_length,map_length,size. }
  split.
  { apply (covers_more _ _ _ _ complete (L.retained _ _ _ _)).
    intros j id tf hit.
    destruct (paired _ _ _ _ _ declared hit) as (actual & found & _ & same).
    apply same_type in same. cbn [snd] in same. subst actual.
    exists (length prior + j). right. now repeat split. }
  split.
  { apply (T.more _ _ _ _ (length prior) flat).
    intros addr a tf [old|[same [slot _]]]; [now left|now right]. }
  split.
  - intros later state w more r stored final extends data addr a tf [old|local].
    + apply Forall_app in data as [before _]. rewrite <- app_assoc.
      eapply (known (m :: later) state w (new ++ more) r);
        [now rewrite stored,app_assoc|assumption| |exact before|exact old].
      intros ref i ty prev. apply extends. now left.
    + apply Forall_app in data as [_ last]. inversion last as [|? ? [resources slots] _].
      left. refine (definition_slice _ m state w (length all) fs fts ctx inst (length prior)
        true true r _ entries I _ _ addr a tf local).
      * rewrite <- app_assoc,nth_error_app2,Nat.sub_diag by lia. reflexivity.
      * intros i fn found. rewrite stored,nth_error_app1.
        -- unfold new. now rewrite nth_error_app2,Nat.add_comm,Nat.add_sub,nth_error_map,found by lia.
        -- unfold new. rewrite app_length,map_length. apply Nat.add_lt_mono_l,nth_error_Some. congruence.
      * split; [intros _; exact resources|]. split.
        -- rewrite decl. intros j ty hit.
           destruct (L.resolve_indices p (length all) (length prior) _ _ _ inst fts (length fs)
             mapped eq_refl (eq_sym count) j ty hit) as (i & slot & registered).
           exists i. split; [assumption|now apply extends].
        -- rewrite sigs. exact (conj eq_refl (conj types_ok slots)).
  - apply Forall_app. split; [now apply earlier|]. constructor; [|constructor].
    split; [apply in_or_app; now right; left|]. split; [reflexivity|].
    split; [reflexivity|]. unfold D.shape,obj.
    cbn [L.global_types L.memory_types L.owner L.guest_instance].
    split; [reflexivity|]. split; [rewrite vars; exact (eq_sym declared_globals)|].
    split; [reflexivity|]. intros absent.
    destruct (BindingSafety.initialized _ _ _ _ _ _ _ init) as [_ empty].
    destruct (empty absent) as [before after].
    rewrite mems,(proj1 (mem before)). cbn [ModuleValidation.build mod_mems]. now rewrite after.
Qed.

(* Choose the actual final offset. No assumption about dispatch,
   signatures, or the existence of closures is left to the caller. *)
Definition compiled all s :=
  exists fs p objects bases, covers all p /\ Forall (simple all) objects /\
    T.valid all (entries s) /\ length bases = length all /\ T.projects bases p /\
    forall w, s_funcs w = fs -> s_tables w = T.tables all (entries s) bases ->
      (forall obj, In obj objects -> resources s w (L.guest_instance obj) (L.owner obj)
        (L.global_types obj) (L.memory_types obj)) ->
      globals s = GlobalValues.words w ->
      Forall2 LinkedStores.memory_agrees (map StateAccess.image (memories s)) (GlobalValues.buffers w) ->
      M.ready all s w p.

Lemma closures all s : library all -> T.valid all (entries s) -> compiled all s.
Proof.
  intros [n build] valid.
  destruct (build n) as (fs & p & objects & size & complete & (bases & len & flat) & known & objs).
  exists fs,p,objects,bases. do 5 (split; [assumption|]).
  intros w stored table_data data words images. split.
  - assert (Forall (L.connected s w p) objects) as attached.
    { apply Forall_forall. intros obj member. split; [exact (data obj member)|].
      destruct (proj1 (Forall_forall _ _) objs obj member) as (here & _ & slot & _).
      exact (T.lookup_table _ _ _ _ valid flat complete _ _ _ _ here eq_refl table_data slot). }
    pose proof (known [] s w [] p ltac:(now rewrite app_nil_r) (eq_trans (f_equal (@length _) stored) size)
      (fun _ _ _ hit => hit) attached) as done.
    now rewrite app_nil_r in done.
  - exists bases,(T.histories all (entries s)). split; [exact words|]. split; [exact images|].
    unfold GlobalValues.tables. rewrite table_data. exact (T.paired_tables _ _ _ _ valid flat complete).
Qed.

Lemma assemble all s :
  loaded all s -> exists w p, covers all p /\ M.ready all s w p /\ D.paired_store all s w.
Proof.
  intros (lib & tables_ok & _ & data & view).
  destruct (closures all s lib tables_ok) as
    (fs & p & objects & bases & complete & objs & _ & _ & _ & build).
  set (w := Build_store_record fs (T.tables all (entries s) bases) (s_mems data) (s_globals data)).
  assert (D.paired_store all s w) as paired by exact (D.Build_paired_store _ _ w
    (D.words _ _ _ view) (D.buffers _ _ _ view) (D.maxima _ _ _ view) (D.bindings _ _ _ view)).
  exists w,p. split; [assumption|]. split; [|exact paired].
  apply build; [reflexivity|reflexivity| |exact (D.words _ _ _ view)|exact (D.buffers _ _ _ view)].
  intros obj member.
  destruct (proj1 (Forall_forall _ _) objs obj member) as (here & _ & _ & shape).
  exact (D.links _ _ _ _ _ _ _ paired here shape).
Qed.

(* A call can start exactly when a registered closure has a tuple
   of WasmCert arguments with the supplied bit patterns. *)
Definition callable (p : program) addr args :=
  exists a vs results,
    map GlobalValues.word vs = args /\ p addr a (Tf (map typeof vs) results).

Definition check_args all addr args :=
  match signature all addr with
  | None => false
  | Some (params,_) => accepts params args
  end.

Theorem arguments all s w p addr args :
  Forall typed all -> covers all p -> M.linked all s w p -> Requests.words64 args ->
  (check_args all addr args = true <-> callable p addr args).
Proof.
  intros types complete linked words. unfold check_args. split.
  - unfold signature.
    destruct (nth_error all (fst addr)) as [m|] eqn:here; [|discriminate].
    destruct (nth_error (funcs m) (snd addr)) as [[id sig]|] eqn:decl; [|discriminate].
    destruct (proj2 (proj1 (Forall_forall _ _) types m (nth_error_In _ _ here)) _ _ _ decl)
      as [[params results] ->].
    cbn [snd TypingBridge.Indexed.tags_of]. intros accepted.
    destruct (Requests.arguments _ _ words accepted) as (vs & <- & <-).
    destruct (complete addr (Tf (map typeof vs) results)) as [a entry];
      [unfold signature; now rewrite here,decl|].
    now exists a,vs,results.
  - intros (a & vs & results & <- & entry).
    rewrite (proj1 (M.registered_at _ _ _ _ _ _ _ linked entry)).
    exact (proj1 (argument_words vs)).
Qed.

Definition observed all s w p plan root addr args budget reply u :=
  (~ callable p addr args /\ reply = (Err (Unsupported,s),budget) /\ u = w) \/
  exists m a vs results,
    map GlobalValues.word vs = args /\ nth_error all (fst addr) = Some m /\
    p addr a (Tf (map typeof vs) results) /\
    M.observed all s w p plan root results m addr a vs budget reply u.

Lemma reject all addr args s budget :
  check_args all addr args = false -> run all addr args s budget = (Err (Unsupported,s),budget).
Proof.
  unfold check_args,signature,run. rewrite lookup.
  destruct (nth_error all _); [rewrite lookup|reflexivity].
  destruct (nth_error (funcs _) _) as [[id [ps rs]]|]; [|reflexivity].
  destruct (code_size _ _); [|reflexivity]. cbn [snd]. now intros ->.
Qed.

Lemma replay plan quota all s w p root addr args budget reply u :
  Forall typed all -> covers all p -> M.linked all s w p -> Requests.words64 args ->
  C.confined plan quota all s -> observed all s w p plan root addr args budget reply u ->
  run all addr args s budget = reply.
Proof.
  intros types complete linked words safe [(invalid & -> & _)|(m & a & vs & results & <- & here & entry & seen)].
  - apply reject. destruct (check_args all addr args) eqn:ok; [|reflexivity].
    exfalso. apply invalid. now apply (arguments _ _ _ _ _ _ types complete linked words).
  - exact (M.replay all s w p plan quota root results m addr a vs budget reply u linked safe here entry seen).
Qed.

(* Every observation preserves the store relation, including one supplied
   by a replay. No separate postcondition is needed in the trace. *)
Lemma preserved plan quota all s w p root addr args budget reply u :
  M.ready all s w p -> D.paired_store all s w -> C.confined plan quota all s ->
  run all addr args s budget = reply ->
  observed all s w p plan root addr args budget reply u ->
  let t := StoreEffects.final_store (fst reply) in
  M.ready all t u p /\ D.paired_store all t u.
Proof.
  intros [linked view] data safe ran [(_ & -> & ->)|(m & a & vs & results & _ & _ & _ & seen)].
  - exact (conj (conj linked view) data).
  - destruct (M.final_view _ _ _ _ _ _ _ _ _ _ _ _ _ _ seen) as [layout paired].
    pose proof (proj1 (proj1 (run_safety all addr args s budget
      (C.images _ _ _ _ safe) (C.capacity _ _ _ _ safe)))) as kept.
    rewrite ran in kept. split; [split; [exact (M.retained _ _ _ _ _ _ linked kept layout)|exact paired]|].
    exact (D.retained _ _ _ _ _ data kept layout paired).
Qed.

Lemma dispatch plan quota all s w p root addr args budget :
  Forall typed all -> covers all p -> M.ready all s w p -> D.paired_store all s w ->
  C.confined plan quota all s -> Requests.words64 args ->
  let reply := run all addr args s budget in
  let t := StoreEffects.final_store (fst reply) in
  exists u, observed all s w p plan root addr args budget reply u /\
    M.ready all t u p /\ D.paired_store all t u.
Proof.
  intros types complete ready data safe words reply t.
  enough (exists u, observed all s w p plan root addr args budget reply u) as [u seen].
  { exists u. split; [assumption|]. exact (preserved plan quota all s w p root addr args budget
      reply u ready data safe eq_refl seen). }
  destruct ready as [linked view].
  pose proof (arguments all s w p addr args types complete linked words) as exact_args.
  destruct (check_args all addr args) eqn:accepted.
  - destruct (proj1 exact_args eq_refl) as (a & vs & results & <- & entry).
    pose proof (proj1 (M.registered_at _ _ _ _ _ _ _ linked entry)) as sig.
    unfold signature in sig.
    destruct (nth_error all (fst addr)) as [m|] eqn:here; [|discriminate].
    destruct (M.execution all s w p plan quota root results m addr a vs budget linked safe view here entry)
      as [u seen].
    exists u. right. now exists m,a,vs,results.
  - assert (~ callable p addr args) as invalid by (intros hit; apply exact_args in hit; discriminate).
    pose proof (reject all addr args s budget accepted) as refused.
    fold reply in refused.
    exists w. now left.
Qed.

Lemma returned plan quota all s addr args budget out left :
  loaded all s -> C.confined plan quota all s -> Requests.words64 args ->
  run all addr args s budget = (out,left) -> loaded all (StoreEffects.final_store out).
Proof.
  intros before safe words ran.
  destruct (assemble _ _ before) as (w & p & complete & ready & data).
  destruct before as (lib & tables_ok & types & _).
  pose proof (dispatch plan quota all s w p (Build_frame [] (Build_instance [] [] [] [] []))
    addr args budget types complete ready data safe words) as after.
  pose proof (run_safety all addr args s budget (C.images _ _ _ _ safe) (C.capacity _ _ _ _ safe)) as ok.
  rewrite ran in ok,after. destruct ok as [[kept _] _]. cbn [fst] in kept.
  split; [assumption|]. split; [now rewrite (StoreEffects.tables_fixed _ _ kept)|].
  split; [assumption|]. destruct after as (u & _ & _ & paired). now exists u.
Qed.

Lemma allocated all s d next t :
  loaded all s -> BindingSafety.approved (LinkedStores.source d) (LinkedStores.sections d) ->
  R.install all s d = Some (next,t) -> loaded next t /\
  forall b, next = S.append all d b -> startup_ok next (length all) b (LinkedStores.sections d).
Proof.
  intros loaded_before valid. unfold R.install.
  destruct (R.imports all s d) as [b|] eqn:bound; [|discriminate].
  destruct (I.budget _ _) as [pages|]; [|discriminate].
  destruct (I.initialize _ _ _ _ _) as [[out u]|] eqn:init; [|discriminate].
  intros [= <- <-].
  destruct (allocate _ _ _ _ _ _ loaded_before valid bound init) as
    [(lib & tables_ok & typed_all & w & view) startup].
  split.
  2: { intros refs same. apply app_inv_head in same. injection same as <-. exact startup. }
  split; [assumption|]. split; [exact tables_ok|]. split; [assumption|]. exists w.
  destruct view. now constructor.
Qed.

Lemma empty quota : loaded [] (I.empty quota).
Proof.
  split; [apply initial|]. split; [apply T.empty|]. split; [constructor|].
  exists (Build_store_record [] [] [] []).
  constructor; [reflexivity|constructor|constructor|intros m bad; contradiction].
Qed.

Definition state (st : S.session) := loaded (fst (fst st)) (snd (fst st)).

Lemma started plan quota limit all s budget key input mode next :
  C.session_ok plan quota limit (all,s,budget) -> loaded all s ->
  C.admissible input -> S.instantiate all s budget key input mode = S.Loaded next ->
  state next.
Proof.
  intros [safe clock] prior. destruct input as [[source extra]|]; [|discriminate].
  intros valid. set (d := LinkedStores.Declaration key source extra).
  change (S.instantiate all s budget key (Some (source,extra)) mode) with (S.load all s budget d mode).
  pose proof (C.prepared all s budget d mode) as start.
  destruct (C.prepare all s d) as [| |b t].
  - rewrite start. destruct mode; try discriminate. now intros [= <-].
  - now rewrite start.
  - destruct start as [made ->].
    pose proof (proj1 (allocated _ _ d _ _ prior valid made)) as ready.
    pose proof (C.before_start _ _ _ _ d _ _ safe valid made) as confined.
    unfold S.installed. destruct mode; [| |discriminate];
      destruct (ModuleValidation.startup _) as [i|]; try discriminate;
      try solve [intros [= <-]; exact ready].
    all: destruct (run _ _ _ _ _) as [out left] eqn:ran;
      pose proof (returned _ _ _ _ _ _ _ _ _ ready confined (Forall_nil _) ran) as after;
      destruct out as [[u value]|[[] u]]; try discriminate; intros [= <-]; exact after.
Qed.

Lemma providers plan quota limit inputs :
  Forall C.suitable inputs ->
  forall prior all s budget next,
    (exists rest, plan = prior ++ inputs ++ rest) -> length all = length prior ->
    C.session_ok plan quota limit (all,s,budget) -> loaded all s ->
    S.load_providers (all,s,budget) inputs = S.Loaded next -> state next.
Proof.
  intros good. induction good as [|[key item] rest checked tail ih];
    intros prior all s budget next [later layout] len safe lib.
  - now intros [= <-].
  - assert (nth_error plan (length all) = Some (key,item)) as offered
      by now rewrite layout,len,nth_error_app2,Nat.sub_diag by lia.
    cbn [S.load_providers fst snd].
    destruct (Requests.provider all key all); [discriminate|].
    match goal with
    | |- context [match ?r with S.Failed _ => _ | S.Loaded _ => _ end] =>
        destruct r as [[[current t] remaining]|fault] eqn:added
    end; [|discriminate].
    assert (C.session_ok plan quota limit (current,t,remaining) /\
      length current = S (length all)) as [after size].
    { destruct item.
      - destruct (C.instantiate _ _ _ _ _ _ _ _ _ _ safe checked added) as [ok more].
        exact (conj ok (more eq_refl)).
      - exact (C.input_provider _ _ _ _ _ _ _ _ _ safe offered checked added).
      - exact (C.output_provider _ _ _ _ _ _ _ _ _ safe offered added). }
    apply (ih (prior ++ [(key,item)]) current t remaining next); [| |exact after|].
    + exists later. now rewrite <- app_assoc.
    + rewrite app_length,size,len. cbn [length]. lia.
    + destruct item as [bytes|data|cap].
      * exact (started _ _ _ _ _ _ _ _ _ _ safe lib checked added).
      * unfold S.input_provider,cond,ltb in added. destruct (Nat.ltb _ _) eqn:fits; [discriminate|].
        injection added as <- <- <-. split; [apply (host _ _ (Some data) (proj1 lib)); reflexivity|].
        split; [apply T.extend; [exact (proj1 (proj2 lib))|exact I]|].
        destruct lib as (_ & _ & types & w & data_before).
        split.
        -- apply Forall_app. split; [assumption|]. constructor; [|constructor].
           split; [repeat constructor; simpl; intuition discriminate|].
           intros [|[|j]] id sig hit; try discriminate. injection hit as _ <-.
           exists (HostExecution.signature (Some data)). reflexivity.
        -- apply Nat.ltb_ge in fits. exact (D.input _ _ _ key data data_before fits).
      * unfold S.output_provider in added. destruct (output s); [discriminate|].
        injection added as <- <- <-. split; [apply (host _ _ None (proj1 lib)); reflexivity|].
        split; [apply T.extend; [exact (proj1 (proj2 lib))|exact I]|].
        destruct lib as (_ & _ & types & w & data_before).
        split.
        -- apply Forall_app. split; [assumption|]. constructor; [|constructor].
           split; [repeat constructor; simpl; intuition discriminate|].
           intros [|[|j]] id sig hit; try discriminate. injection hit as _ <-.
           exists (HostExecution.signature None). reflexivity.
        -- exists w. exact (D.output_added _ _ _ key cap data_before).
Qed.

(* The general capability invariant also permits internal calls with
   arbitrary natural numbers. The executable passes 64-bit words. *)
Inductive reachable (plan : C.sources) quota limit : S.session -> Prop :=
| prefix_loaded prior rest next :
    plan = prior ++ rest ->
    S.load_providers ([],I.empty quota,(limit,0)) prior = S.Loaded next ->
    reachable plan quota limit next
| before_start all s budget d next t :
    reachable plan quota limit (all,s,budget) ->
    BindingSafety.approved (LinkedStores.source d) (LinkedStores.sections d) ->
    R.install all s d = Some (next,t) ->
    reachable plan quota limit (next,t,budget)
| after_start all s budget key input mode next :
    reachable plan quota limit (all,s,budget) ->
    C.admissible input ->
    S.instantiate all s budget key input mode = S.Loaded next ->
    reachable plan quota limit next
| after_call all s budget addr args out remaining :
    reachable plan quota limit (all,s,budget) ->
    Requests.words64 args ->
    run all addr args s budget = (out,remaining) ->
    reachable plan quota limit (all,StoreEffects.final_store out,remaining).

Lemma stage plan quota limit st :
  reachable plan quota limit st -> C.stage plan quota limit st.
Proof.
  intros path. induction path.
  - eapply C.linked; eassumption.
  - eapply C.allocated; eassumption.
  - eapply C.started; eassumption.
  - eapply C.returned; eassumption.
Qed.

Theorem stages plan quota limit st :
  Forall C.suitable plan -> reachable plan quota limit st -> state st.
Proof.
  intros good path. induction path.
  - assert (Forall C.suitable prior) as valid by (rewrite H,Forall_app in good; tauto).
    refine (providers plan quota limit prior valid [] [] (I.empty quota) (limit,0) _
      (ex_intro _ rest H) eq_refl (conj (C.initial _ _) (C.fresh_fuel _)) _ H0).
    apply empty.
  - exact (proj1 (allocated _ _ d _ _ IHpath H H0)).
  - exact (started _ _ _ _ _ _ _ _ _ _ (C.stages _ _ _ _ good (stage _ _ _ _ path)) IHpath H H0).
  - exact (returned _ _ _ _ _ _ _ _ _ IHpath
      (proj1 (C.stages _ _ _ _ good (stage _ _ _ _ path))) H H0).
Qed.

Definition linked plan pages limit :=
  forall all s budget, reachable plan pages limit (all,s,budget) ->
    compiled all s /\ exists w p, covers all p /\ M.ready all s w p /\ D.paired_store all s w.

Theorem staged plan pages limit : Forall C.suitable plan -> linked plan pages limit.
Proof.
  intros good all s budget path.
  pose proof (stages _ _ _ _ good path) as ready.
  split; [apply closures; [apply ready|apply ready]|now apply assemble].
Qed.

(* Run any typed entry. The guest closures, shared data and host
   addresses are derived from the loader and prior calls. *)
Theorem calls plan pages limit all s budget :
  Forall C.suitable plan -> reachable plan pages limit (all,s,budget) ->
  exists w p, forall root results addr args,
    signature all addr = Some (tags (Tf (map typeof args) results)) ->
    let reply := run all addr (map GlobalValues.word args) s budget in
    exists m a u, nth_error all (fst addr) = Some m /\
      p addr a (Tf (map typeof args) results) /\
      M.observed all s w p plan root results m addr a args budget reply u /\
      M.ready all (StoreEffects.final_store (fst reply)) u p /\
      M.unmetered all s w p plan pages root results addr a args.
Proof.
  intros good path.
  destruct (proj2 (staged _ _ _ good _ _ _ path)) as (w & p & complete & ready & _).
  exists w,p. intros root results addr args typed reply.
  destruct (complete _ _ typed) as [a entry].
  destruct (M.staged _ _ _ good _ _ _ (stage _ _ _ _ path) _ _ ready root results addr a args entry)
    as (m & u & here & observed & retained & _ & stream).
  exists m,a,u. exact (conj here (conj entry (conj observed (conj retained stream)))).
Qed.
