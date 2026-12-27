(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia Strings.Byte ZArith Relations.Relation_Operators.
From Wasm Require Import datatypes operations opsem binary_format_parser interpreter_func instantiation_spec instantiation_func
  instantiation_properties interp_instantiate_sound.
From Proof Require UnicodeNames.
From Proof Require Instantiation.
From Proof Require Import IndexDecoding FunctionBridge BodyStream CodeSection ModuleFraming ContextDecoding
  ModuleContext ModuleValidation ImportResolution SegmentPlacement OffsetEvaluation
  GlobalValues StoreViews SharedStore LinkedStores GlobalWrites FunctionExecution.
Import ListNotations interpreter_func.EmptyHost.

(* A provider's labels contain module-local indices. Keep the defining
   module's functions and resource slots so a re-export can forward them. *)
Record scope := Scope {
  public : provider;
  id : nat;
  refs : list (nat * nat);
  slots : list nat;
  buffers : list nat;
  arrays : list nat
}.

Definition project p d i v bases :=
  match d with
  | Func _ => exists a, v = MED_func (Mk_funcidx a) /\
      F.project bases (F.address (id p) (refs p) i) = Some a
  | Table _ _ => i < length (arrays p) /\ v = MED_table (Mk_tableidx (nth i (arrays p) 0))
  | Memory _ _ => i < length (buffers p) /\ v = MED_mem (Mk_memidx (nth i (buffers p) 0))
  | Global _ _ => i < length (slots p) /\ v = MED_global (Mk_globalidx (nth i (slots p) 0))
  end.

Definition registered_at bases p actual :=
  provider_name (public p) = provider_name actual /\
  forall key d,
    let index := field (provider_exports (public p)) key (kind d) in
    match option_map modexp_desc (List.find (named key d) (registered actual)) with
    | None => index = None
    | Some v => exists i, index = Some i /\ project p d i v bases
    end.

Lemma retain bases base env providers :
  Forall2 (registered_at bases) env providers ->
  Forall2 (registered_at (bases ++ [base])) env providers.
Proof.
  intros paired. induction paired as [|p a env all [name lookup] rest ih]; [constructor|].
  constructor; [|exact ih]. split; [exact name|]. intros key d.
  specialize (lookup key d).
  destruct (option_map modexp_desc _) as [v|]; [|exact lookup].
  destruct lookup as [i [hit related]].
  exists i. split; [exact hit|]. destruct d; try exact related.
  destruct related as [addr [eq at_addr]]. exists addr. split; [exact eq|now apply F.retained].
Qed.

Definition find_field env (item : item_type) :=
  let '(source,key,d) := item in
  match List.find (fun p => equal (provider_name (public p)) source) env with
  | None => None
  | Some p => option_map (fun i => (p,i)) (field (provider_exports (public p)) key (kind d))
  end.

Lemma find_projected bases env all item :
  Forall2 (registered_at bases) env all ->
  match lookup all item with
  | None => find_field env item = None
  | Some v => exists p i, find_field env item = Some (p,i) /\ project p (snd item) i v bases
  end.
Proof.
  destruct item as [[src key] d]. intros paired.
  induction paired as [|p a env all [name fields] rest ih]; [reflexivity|].
  cbn [find_field lookup List.find snd]. rewrite name.
  destruct (equal (provider_name a) src); [|exact ih].
  specialize (fields key d). destruct (option_map modexp_desc _).
  - destruct fields as [i [found addr]]. exists p,i. now rewrite found.
  - now rewrite fields.
Qed.

Definition install p d i r :=
  let make := Request (input r) in
  let gs := global_refs r in let fs := functions r in
  let ms := memory_addrs r in let ts := table_addrs r in
  match d with
  | Func _ => make gs (F.address (id p) (refs p) i :: fs) ms ts
  | Global t w => make ((nth i (slots p) 0,t,w) :: gs) fs ms ts
  | Memory _ _ => make gs fs (nth i (buffers p) 0 :: ms) ts
  | Table _ _ => make gs fs ms (nth i (arrays p) 0 :: ts)
  end.

Fixpoint bind env r items :=
  match items with
  | [] => Some (Request r [] [] [] [])
  | item :: rest =>
    match find_field env item, bind env r rest with
    | Some (p,i), Some tail => Some (install p (snd item) i tail)
    | _, _ => None
    end
  end.

Lemma resolve_refs bases env all r items vs :
  Forall2 (registered_at bases) env all ->
  addresses all items = Some vs ->
  exists r', bind env r items = Some r' /\ input r' = r /\ imports_at bases r' vs.
Proof.
  intros paired. unfold addresses. revert vs.
  induction items as [|item items ih]; intros vs.
  - intros [= <-]. eexists. split; [reflexivity|]. repeat split; constructor.
  - cbn [map list_extra.those0].
    destruct (lookup all item) as [v|] eqn:head; [|discriminate].
    destruct (list_extra.those0 _) as [tail|] eqn:done; [|discriminate].
    intros [= <-]. destruct (ih tail eq_refl) as [r' [bound [same [gs [fs [ms ts]]]]]].
    pose proof (find_projected _ _ _ item paired) as field.
    rewrite head in field. destruct field as [p [i [found projected]]].
    exists (install p (snd item) i r'). split; [cbn [bind]; now rewrite found, bound|].
    split; [destruct (snd item); exact same|].
    destruct (snd item); cbn [project] in projected;
      try (destruct projected as [_ ->]).
    + destruct projected as [a [-> ok]]. split; [exact gs|].
      split; [constructor; assumption|]. auto.
    + split; [exact gs|]. split; [exact fs|]. split; [exact ms|].
      cbn [install table_addrs ext_tabs seq.pmap ssrfun.Option.apply map]. now f_equal.
    + split; [exact gs|]. split; [exact fs|]. split; [|exact ts].
      cbn [install memory_addrs ext_mems seq.pmap ssrfun.Option.apply map]. now f_equal.
    + split; [|auto]. cbn [install global_refs GlobalValues.imports ext_globs
        seq.pmap ssrfun.Option.apply map]. now f_equal.
Qed.

(* Lookup precedes the signature and limits checks. An absent provider,
   missing field or wrong export kind stops binding at this stage. *)
Theorem missing_import bases env all r items :
  Forall2 (registered_at bases) env all ->
  (bind env r items = None <-> addresses all items = None).
Proof.
  intros paired. split.
  - intros failed. destruct (addresses all items) as [vs|] eqn:ok; [|reflexivity].
    destruct (resolve_refs _ _ _ r _ _ paired ok) as [bound [made _]]. congruence.
  - unfold addresses. induction items as [|item items ih]; [discriminate|].
    cbn [map list_extra.those0 bind]. destruct (lookup all item) as [v|] eqn:found.
    + destruct (list_extra.those0 _) as [vs|]; [discriminate|].
      rewrite (ih eq_refl). now destruct (find_field env item) as [[p i]|].
    + pose proof (find_projected _ _ _ item paired) as field.
      rewrite found in field. now rewrite field.
Qed.

Definition valid_export inst e :=
  match modexp_desc e with
  | MED_func (Mk_funcidx i) => i < length (inst_funcs inst)
  | MED_table (Mk_tableidx i) => i < length (inst_tab inst)
  | MED_mem (Mk_memidx i) => i < length (inst_memory inst)
  | MED_global (Mk_globalidx i) => i < length (inst_globs inst)
  end.

Lemma export_indices s m vs ins outs values allocated inst exps :
  module_typing m ins outs ->
  seq.all2 (external_type_checker s) vs ins = true ->
  interp_alloc_module host_function_eqType s m vs values = (allocated,inst,exps) ->
  length (inst_globs inst) = length (ext_globs vs) + length (mod_globals m) ->
  Forall (valid_export inst) (mod_exports m).
Proof.
  intros typed checked alloc globals.
  pose proof (function_count _ _ _ _ _ _ _ _ checked alloc) as count.
  destruct (R.layout _ _ _ _ _ _ _ alloc) as [_ [mem_addr tab_addr]].
  assert (Forall2 (external_typing host_function_eqType s) vs ins) as types.
  { eapply Forall2_all2_impl; [|exact checked]. apply external_type_checker_sound. }
  destruct (vt_imps_comp_len _ _ _ _ types) as [_ [nt [nm ng]]].
  destruct m as [ts fs tabs ms gs es ds start imps exports]. cbn [module_typing] in typed.
  destruct typed as [fts [gts [funcs [_ [_ [globs [_ [_ [_ [_ valid]]]]]]]]]].
  apply paired_length in funcs, globs.
  cbn [mod_funcs mod_mems mod_tables mod_globals] in count, mem_addr, tab_addr, globals.
  clear -valid funcs globs count globals mem_addr tab_addr nt nm ng.
  cbn [mod_exports]. induction valid as [|[key [[i]|[i]|[i]|[i]]] t xs ys first rest ih];
    constructor; try exact ih;
    destruct t; try discriminate;
    apply Bool.andb_true_iff in first as [bound _]; apply (ssrbool.elimT ssrnat.ltP) in bound;
    cbn [modexp_desc tc_func_t tc_table tc_memory tc_global] in bound;
    rewrite app_length, ?map_length in bound;
    cbn [valid_export modexp_desc].
  - now rewrite count, funcs.
  - rewrite tab_addr, app_length, map_length, nt.
    rewrite <- (seq.size_iota (length (s_tables s)) (length tabs)) in bound. exact bound.
  - rewrite mem_addr, app_length, map_length, nm.
    rewrite <- (seq.size_iota (length (s_mems s)) (length ms)) in bound. exact bound.
  - now rewrite globals, globs, ng.
Qed.

Definition publish inst (e : module_export) :=
  Build_module_export (modexp_name e) (export_get_v_ext inst (modexp_desc e)).

Lemma export_lookup inst es key d :
  option_map modexp_desc (List.find (named key d) (map (publish inst) es)) =
    option_map (export_get_v_ext inst)
      (option_map modexp_desc (List.find (named key d) es)).
Proof.
  induction es as [|[label [[i]|[i]|[i]|[i]]] es ih]; [reflexivity|..];
    destruct d; cbn [map List.find named publish export_get_v_ext modexp_name modexp_desc];
    destruct (equal (bytes label) key); try reflexivity; exact ih.
Qed.

Lemma exported_address bases inst p es key d v :
  slots p = inst_globs inst -> arrays p = inst_tab inst -> buffers p = inst_memory inst ->
  functions_at bases (id p) (refs p) inst ->
  Forall (valid_export inst) es ->
  option_map modexp_desc (List.find (named key d) (map (publish inst) es)) = Some v ->
  exists i, field (map expose es) key (kind d) = Some i /\ project p d i v bases.
Proof.
  intros gs ts ms funcs bound. rewrite export_lookup, <- field_lookup.
  destruct (field (map expose es) key (kind d)) as [i|] eqn:field_hit; [|discriminate].
  intros [= <-]. exists i. split; [reflexivity|].
  assert (valid_export inst (Build_module_export [] (address d i))) as inside.
  { pose proof (field_lookup es key d) as found. rewrite field_hit in found.
    destruct (List.find _ es) as [e|] eqn:hit; [|discriminate].
    apply List.find_some in hit as [member _]. rewrite Forall_forall in bound.
    specialize (bound _ member). unfold valid_export in *. cbn [modexp_desc].
    injection found as eq. now rewrite <- eq in bound. }
  destruct d; cbn [project address export_get_v_ext];
    cbn [valid_export modexp_desc address] in inside;
    try (rewrite gs || rewrite ts || rewrite ms); try (now split).
  exists (nth i (inst_funcs inst) 0). split; [reflexivity|].
  specialize (funcs _ inside).
  rewrite List.nth_error_nth' with (d:=0) in funcs by exact inside. exact funcs.
Qed.

Definition register id (r : request) st :=
  Scope (Provider (name r) (map export_of (labels (sections r)))) id (functions r)
    (map R.slot (global_refs r) ++ seq.iota (length (globals st)) (length (variables (source r))))
    (memory_addrs r ++ seq.iota (length (memories st)) (length (mems (source r))))
    (table_addrs r ++ seq.iota (length (histories st)) (length (tabs (source r)))).

Lemma register_agrees bases st s r wasm vs final inst exps start :
  agrees bases st s -> imports_at bases r vs -> corresponding r wasm ->
  interp_instantiate s wasm vs = Some (final,inst,exps,start) ->
  registered_at (bases ++ [length (s_funcs s)]) (register (length bases) r st)
    (Provider (name r) exps).
Proof.
  intros [words_ok [mem_ok tab_ok]] [refs_ok [func_ok [ms ts]]] pair ok.
  destruct (pair_effects _ _ _ _ _ _ _ _ pair ok) as [mems_eq [tabs_eq [small
    [values [allocated [alloc [_ [_ [_ [_ [_ init]]]]]]]]]]].
  pose proof (allocated_targets _ _ _ _ _ _ _ _ _ alloc func_ok) as targets.
  destruct (R.layout _ _ _ _ _ _ _ alloc) as [_ [maddr taddr]].
  assert (exps = map (publish inst) (mod_exports wasm)) as exposed.
  { unfold interp_alloc_module in alloc.
    repeat match type of alloc with context [let '(_,_) := ?p in _] => destruct p end.
    now inversion alloc. }
  destruct pair as [_ [tfs [fs [gs [fts [defs [ins [es [ds [outs
    [shape [_ [_ [_ [_ [_ [_ [gm [_ [_ [typed sound]]]]]]]]]]]]]]]]]]]]].
  destruct (init _ refs_ok) as [new [xs [made [slots_ok _]]]].
  rewrite map_app, (R.fresh_globals _ _ _ _ _ _ _ made) in slots_ok.
  assert (Forall (valid_export inst) (mod_exports wasm)) as valid.
  { unfold interp_instantiate in ok. rewrite typed in ok.
    destruct (seq.all _ defs); [|discriminate].
    destruct (seq.all2 (external_type_checker s) vs ins) eqn:checked; [|discriminate].
    eapply export_indices; [apply sound; reflexivity|exact checked|exact alloc|].
    rewrite <- slots_ok, app_length, refs_ok, shape.
    cbn [build mod_globals]. rewrite <- (paired_length _ _ _ gm).
    unfold GlobalValues.imports. rewrite map_length. f_equal. apply seq.size_iota. }
  rewrite exposed. rewrite shape in valid |- *. cbn [build mod_exports] in valid |- *.
  split; [reflexivity|]. intros key d. cbn [register public provider_exports registered].
  destruct (option_map modexp_desc _) as [v|] eqn:found.
  2: { rewrite export_lookup, <- field_lookup in found.
       destruct (field _ _ _); [discriminate|reflexivity]. }
  eapply exported_address; [| | |exact targets|exact valid|exact found].
  - cbn [register slots]. now rewrite words_ok.
  - cbn [register arrays]. pose proof (paired_length _ _ _ tab_ok) as count.
    unfold tables in count. rewrite map_length in count. rewrite count, ts.
    rewrite tabs_eq in taddr. exact (eq_sym taddr).
  - cbn [register buffers]. pose proof (paired_length _ _ _ mem_ok) as count.
    unfold GlobalValues.buffers in count. rewrite map_length in count. rewrite count, ms.
    rewrite mems_eq in maddr. exact (eq_sym maddr).
Qed.

(* The address returned by the reference instantiator is a boundary
   between initialization and execution. Check its presence and its
   defining function, including when a provider re-exports the start. *)
Definition start_target id (r : request) :=
  option_map (F.address id (functions r)) (startup (sections r)).

Lemma selected_start s m vs ins outs values allocated inst exps final start :
  module_type_checker m = Some (ins,outs) ->
  module_typing m ins outs ->
  interp_alloc_module host_function_eqType s m vs values = (allocated,inst,exps) ->
  interp_instantiate s m vs = Some (final,inst,exps,start) ->
  match mod_start m with
  | None => start = None
  | Some st => let 'Mk_funcidx i := modstart_func st in
      i < length (inst_funcs inst) /\ start = nth_error (inst_funcs inst) i
  end.
Proof.
  intros check typed alloc. unfold interp_instantiate. rewrite check.
  destruct (seq.all2 (external_type_checker s) vs ins) eqn:ok; [|discriminate].
  pose proof (function_count _ _ _ _ _ _ _ _ ok alloc) as count.
  repeat match goal with
    | |- context [let '(_,_) := ?p in _] => destruct p as [[? ?] ?]
    | |- context [match ?p with Some _ => _ | None => None end] => destruct p; [|discriminate]
    | |- context [if ?c then _ else None] => destruct c; [|discriminate]
    end.
  intros result. inversion result; subst.
  destruct m as [ts fs tabs ms gs es ds [ [[i]] |] imps exports]; [|reflexivity].
  cbn [module_typing] in typed.
  destruct typed as [fts [gts [funcs [_ [_ [_ [_ [_ [valid _]]]]]]]]].
  apply paired_length in funcs.
  cbn [pred_option module_start_typing modstart_func tc_func_t] in valid.
  apply Bool.andb_true_iff in valid as [bound _]. apply (ssrbool.elimT ssrnat.ltP) in bound.
  split; [|reflexivity]. cbn [mod_funcs] in count.
  rewrite count, funcs. now rewrite app_length in bound.
Qed.

Lemma start_agrees bases s r wasm vs final inst exps start :
  imports_at bases r vs -> corresponding r wasm ->
  interp_instantiate s wasm vs = Some (final,inst,exps,start) ->
  target (bases ++ [length (s_funcs s)]) (start_target (length bases) r) start.
Proof.
  intros [_ [funcs _]] pair ok.
  destruct (pair_effects _ _ _ _ _ _ _ _ pair ok) as [_ [_ [_ [values [allocated [alloc _]]]]]].
  pose proof (allocated_targets _ _ _ _ _ _ _ _ _ alloc funcs) as targets.
  destruct pair as [_ [ts [fs [gs [fts [defs [ins [es [ds [outs
    [shape [_ [_ [_ [_ [_ [_ [_ [_ [_ [typed sound]]]]]]]]]]]]]]]]]]]]].
  destruct (seq.all _ defs).
  2: { unfold interp_instantiate in ok. now rewrite typed in ok. }
  pose proof (selected_start _ _ _ _ _ _ _ _ _ _ _ typed (sound eq_refl) alloc ok) as selected.
  rewrite shape in selected. cbn [build mod_start] in selected. unfold start_target.
  destruct (startup (sections r)) as [i|]; [|now rewrite selected].
  destruct selected as [inside ->]. exact (targets i inside).
Qed.

(* Resolve imports before each load. Only decoded declarations and
   provider names cross the boundary into this computation. *)
Fixpoint replay env ds st :=
  match ds with
  | [] => Some (env, st)
  | d :: rest =>
    match bind env d (linked (source d)) with
    | None => None
    | Some r =>
      match start_target (length env) r, load (length env) r st with
      | None, Some next => replay (env ++ [register (length env) r st]) rest next
      | _, _ => None
      end
    end
  end.

(* A successful WasmCert chain. Start execution would require an extra
   state transition between initialization and the next link. *)
Inductive links : list provider -> list nat -> store_record -> list declaration ->
    list module -> list provider -> list nat -> store_record -> Prop :=
| done all bases s : links all bases s [] [] all bases s
| more all bases s d wasm vs mid inst exps ds modules providers final_bases final :
    addresses all (linked (source d)) = Some vs ->
    interp_instantiate s wasm vs = Some (mid,inst,exps,None) ->
    links (all ++ [Provider (name d) exps]) (bases ++ [length (s_funcs s)])
      mid ds modules providers final_bases final ->
    links all bases s (d :: ds) (wasm :: modules) providers final_bases final.

Definition registry bases env all :=
  length env = length bases /\ Forall2 (registered_at bases) env all.

(* Prepare the next module up to the point where its start would run.
   The registry remains unchanged at this boundary. *)
Theorem prepare_next all bases env st s d wasm vs final inst exps start :
  registry bases env all -> agrees bases st s -> corresponding d wasm ->
  addresses all (linked (source d)) = Some vs ->
  interp_instantiate s wasm vs = Some (final,inst,exps,start) ->
  exists r next,
    bind env d (linked (source d)) = Some r /\ input r = d /\
    imports_at bases r vs /\ load (length env) r st = Some next /\
    agrees (bases ++ [length (s_funcs s)]) next final /\
    target (bases ++ [length (s_funcs s)]) (start_target (length env) r) start.
Proof.
  intros [size registered] same paired resolved ok.
  destruct (resolve_refs _ _ _ d _ _ registered resolved) as [r [bound [<- imported]]].
  destruct (pair_effects _ _ _ _ _ _ _ _ paired ok) as [ms [ts [small init]]].
  destruct (replay_step _ _ _ _ _ _ _ _ _ same imported ms ts small init)
    as [next [loaded after]].
  exists r,next. rewrite size. split; [exact bound|]. split; [reflexivity|].
  split; [exact imported|]. split; [exact loaded|]. split; [exact after|].
  eapply start_agrees; eassumption.
Qed.

Lemma extend_registry bases env all st s r wasm vs final inst exps start :
  registry bases env all -> agrees bases st s -> imports_at bases r vs ->
  corresponding r wasm -> interp_instantiate s wasm vs = Some (final,inst,exps,start) ->
  registry (bases ++ [length (s_funcs s)]) (env ++ [register (length env) r st])
    (all ++ [Provider (name r) exps]).
Proof.
  intros [size registered] same imported pair ok. split.
  - now rewrite !app_length, size.
  - apply Forall2_app; [now apply retain|]. constructor; [|constructor].
    rewrite size. eapply register_agrees; eassumption.
Qed.

(* Replay the selected closure's writes even if it eventually traps.
   Only normal completion extends the published registry. *)
Theorem run_start all bases env st s d wasm vs final inst exps addr changes after how :
  registry bases env all -> agrees bases st s -> corresponding d wasm ->
  addresses all (linked (source d)) = Some vs ->
  interp_instantiate s wasm vs = Some (final,inst,exps,Some addr) ->
  start_writes final addr changes after how ->
  exists r next,
    bind env d (linked (source d)) = Some r /\
    load (length env) r st = Some next /\
    target (bases ++ [length (s_funcs s)]) (start_target (length env) r) (Some addr) /\
    (forall f, reduce_trans (host_instance:=host_instance)
      (tt,final,f,[AI_invoke addr]) (tt,after,f,Instantiation.terminal_code how)) /\
    agrees (bases ++ [length (s_funcs s)]) (commit_globals next changes) after /\
    (how = Instantiation.Finished ->
      registry (bases ++ [length (s_funcs s)]) (env ++ [register (length env) r st])
        (all ++ [Provider (name d) exps])).
Proof.
  intros reg same pair resolve ok recognized.
  destruct (prepare_next _ _ _ _ _ _ _ _ _ _ _ _ reg same pair resolve ok)
    as [r [next [bound [<- [imported [loaded [initialized selected]]]]]]].
  exists r,next. split; [exact bound|]. split; [exact loaded|]. split; [exact selected|].
  split; [intro f; eapply write_invocation; exact recognized|].
  split; [eapply write_effects; eassumption|].
  intros _. eapply extend_registry; eassumption.
Qed.

(* A start and its callees may use different instances. On a trap their
   earlier writes survive, and only a normal return extends the registry. *)
Theorem run_mixed_start all bases env st s d wasm vs initial inst exps addr owner ts code :
  registry bases env all -> agrees bases st s -> corresponding d wasm ->
  addresses all (linked (source d)) = Some vs ->
  interp_instantiate s wasm vs = Some (initial,inst,exps,Some addr) ->
  nth_error (s_funcs initial) addr = Some (FC_func_native owner (Tf [] []) ts code) ->
  exists r next,
    bind env d (linked (source d)) = Some r /\
    load (length env) r st = Some next /\
    target (bases ++ [length (s_funcs s)]) (start_target (length env) r) (Some addr) /\
    forall budget final result caller,
      executes budget (MemoryExecution.layout initial) (callee_frame owner [] ts) [] next code final result ->
      (result = Some [] \/ result = None) /\
      exists after, agrees (bases ++ [length (s_funcs s)]) final after /\
        reduce_trans (host_instance:=host_instance)
          (tt,initial,caller,[AI_invoke addr]) (tt,after,caller,result_code result) /\
        (result = Some [] ->
          registry (bases ++ [length (s_funcs s)]) (env ++ [register (length env) r st])
            (all ++ [Provider (name d) exps])).
Proof.
  intros reg same pair resolve ok closure.
  destruct (prepare_next _ _ _ _ _ _ _ _ _ _ _ _ reg same pair resolve ok)
    as [r [next [bound [<- [imported [loaded [initialized selected]]]]]]].
  exists r,next. split; [exact bound|]. split; [exact loaded|]. split; [exact selected|].
  intros budget final result caller body. split.
  { pose proof (result_types _ _ _ _ _ _ _ _ body) as typed.
    destruct result as [[|v rest]|]; [now left|discriminate|now right]. }
  destruct (execute_invocation _ budget _ _ addr [] _ _ _ _ _ _ caller initialized closure body)
    as [after [post [_ steps]]].
  exists after. split; [exact post|]. split; [exact steps|].
  intros _. eapply extend_registry; eassumption.
Qed.

Lemma replay_agrees all bases s ds modules providers final_bases final :
  links all bases s ds modules providers final_bases final ->
  Forall2 corresponding ds modules ->
  forall env st, registry bases env all -> agrees bases st s ->
    exists current result,
      replay env ds st = Some (current,result) /\
      registry final_bases current providers /\ agrees final_bases result final.
Proof.
  intros run. induction run as
    [all bases s|all bases s d wasm vs mid inst exps ds modules providers final_bases final
      resolved ok rest ih]; intros pairs env st [size registered] same.
  - exists env,st. repeat split; try assumption; apply same.
  - inversion pairs as [|? ? ? ? first paired]; subst.
    destruct (prepare_next _ _ _ _ _ _ _ _ _ _ _ _ (conj size registered)
      same first resolved ok) as [r [next [bound [<- [imported [loaded [after target_ok]]]]]]].
    cbn [replay]. rewrite bound, loaded.
    destruct (start_target (length env) r); [contradiction|].
    apply ih; [exact paired| |exact after].
    eapply extend_registry; [now split|exact same|exact imported|exact first|exact ok].
Qed.

Theorem linked_stores check inputs ds :
  Forall2 (decoded_request check) inputs ds ->
  exists modules, Forall2 corresponding ds modules /\
    forall providers bases final,
    links [] [] empty_store_record ds modules providers bases final ->
    exists env result,
      replay [] ds (State [] [] []) = Some (env,result) /\
      registry bases env providers /\ agrees bases result final.
Proof.
  intros decoded. destruct (pair_modules _ _ _ decoded) as [modules paired].
  exists modules. split; [exact paired|]. intros providers bases final run.
  apply (replay_agrees _ _ _ _ _ _ _ _ run paired); repeat split; constructor.
Qed.

(* A failed lookup blocks the rest of the batch. The prefix is the
   registry and store computed by the very same replay. *)
Lemma replay_append env ds st current result :
  replay env ds st = Some (current,result) ->
  forall rest, replay env (ds ++ rest) st = replay current rest result.
Proof.
  revert env st. induction ds as [|d ds ih]; intros env st; cbn [replay app].
  - intros [= -> ->]. reflexivity.
  - destruct (bind _ _ _) as [r|]; [|discriminate].
    destruct (start_target _ _) as [addr|]; [discriminate|].
    destruct (load _ _ _) as [next|]; [apply ih|discriminate].
Qed.

Corollary missing_after_links ds env st bases providers d rest :
  replay [] ds (State [] [] []) = Some (env,st) ->
  registry bases env providers ->
  addresses providers (linked (source d)) = None ->
  replay [] (ds ++ d :: rest) (State [] [] []) = None.
Proof.
  intros prefix [_ paired] missing.
  rewrite (replay_append _ _ _ _ _ prefix). cbn [replay].
  now rewrite (proj2 (missing_import _ _ _ d _ paired) missing).
Qed.

(* Shared binary fixtures. Check each WasmCert instantiation against a
   concrete store so that later steps need not re-evaluate the earlier
   modules. The CLI consumes the same bytes from context_cases.py. *)
Definition decode_named name input :=
  option_map (fun '(m,x) => Declaration name m x)
    (decode UnicodeNames.utf8 (bytes input)).

Definition example_imports env input :=
  option_map (fun c =>
    option_map (fun r => (functions r, map R.slot (global_refs r), memory_addrs r, table_addrs r))
      (bind env c (linked (source c)))) (decode_named [99] input).

(* The start selects import 0, forwarded from provider function 1.
   Check the projected target and invoke the closure in WasmCert. *)
Definition start_example provider relay consumer :=
  match decode_named [101;110;118] provider, decode_named [98] relay, decode_named [99] consumer with
  | Some a, Some b, Some c =>
    match replay [] [a;b] (State [] [] []) with
    | Some (env, _) => option_bind (start_target (length env)) (bind env c (linked (source c)))
    | None => None
    end
  | _, _, _ => None
  end.

Definition int_value n := VAL_int32 (Wasm_int.Int32.repr n).

Definition start_modules a b c first second changes last how :=
  let ty := [Tf [] []] in
  let owner := Build_instance [Tf [] []; Tf [] [T_i32]] [0;1;2] [] [] [0] in
  let alias := Build_instance ty [1] [] [] [] in
  let fn := MED_func (Mk_funcidx 1) in
  let exports := [Build_module_export [x66] fn] in
  let getter := Build_module_export [x67] (MED_func (Mk_funcidx 2)) in
  let store := fun n => (Build_store_record
    [FC_func_native owner (Tf [] []) [T_i64] first;
     FC_func_native owner (Tf [] []) [T_i64] second;
     FC_func_native owner (Tf [] [T_i32]) [] [BI_get_global 0]]
    [] [] [Build_global MUT_mut (int_value n)] : store_record) in
  let s := store 0%Z in
  option_bind (fun m => interp_instantiate empty_store_record m [])
    (binary_format_parser.run_parse_module a) = Some (s,owner,exports ++ [getter],None) /\
  let env := [Provider [101;110;118] (exports ++ [getter])] in
  let by_name registry bytes :=
    match decode_named [] bytes, binary_format_parser.run_parse_module bytes with
    | Some d, Some m => Instantiation.by_name registry s (source d) m
    | _,_ => None
    end in
  by_name env b = Some (s,alias,exports,None) /\
  by_name (env ++ [Provider [98] exports]) c = Some (s,alias,[],Some 1) /\
  start_writes s 1 changes (store last) how /\
  reduce_trans (host_instance:=host_instance)
    (tt,s,Build_frame [] alias,[AI_invoke 1])
    (tt,store last,Build_frame [] alias,Instantiation.terminal_code how).

Print Assumptions run_start.
Print Assumptions run_mixed_start.
Print Assumptions linked_stores.
Print Assumptions missing_after_links.
