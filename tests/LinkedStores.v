(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia NArith.
From Wasm Require Import datatypes interpreter_func instantiation_spec instantiation_func
  instantiation_properties.
From Proof Require Import IndexDecoding FunctionBridge BodyStream CodeSection ContextDecoding
  ModuleContext ModuleValidation ImportResolution SegmentPlacement OffsetEvaluation
  GlobalValues StoreViews SharedStore.
Import ListNotations interpreter_func.EmptyHost.

(* Select a shared resource by its resolved store address. If there is no
   resource, only a module with no segments of this kind can succeed. *)
Section Update.
Context {A B C : Type} (view : B -> C) (rel : A -> C -> Prop).
Variable write : A -> option A.
Variable parts : list chunk.

Definition absent (xs : list A) :=
  match parts with [] => Some xs | _ => None end.

Fixpoint update (selected : option nat) (xs : list A) : option (list A) :=
  match selected, xs with
  | Some 0, x :: tail => option_map (fun next => next :: tail) (write x)
  | Some (S i), x :: tail => option_map (cons x) (update (Some i) tail)
  | _, _ => absent xs
  end.

Lemma unchanged xs ys zs :
  Forall2 rel xs (map view ys) -> same_except None ys zs ->
  Forall2 rel xs (map view zs).
Proof.
  intros old [len same]. enough (ys = zs) by congruence.
  clear old. revert zs len same. induction ys as [|y ys ih]; intros [|z zs] len same;
    try discriminate; [reflexivity|].
  pose proof (same 0 y ltac:(discriminate) eq_refl) as hit. injection hit as ->.
  f_equal. apply ih; [now injection len|].
  intros i u _ found. apply (same (S i)); [discriminate|exact found].
Qed.

Lemma update_agrees xs ys zs selected :
  Forall2 rel xs (map view ys) ->
  same_except selected ys zs -> destination parts selected ys ->
  (forall i x y, selected = Some i -> nth_error ys i = Some y -> rel x (view y) ->
    exists u v, write x = Some u /\ nth_error zs i = Some v /\ rel u (view v)) ->
  exists next, update selected xs = Some next /\ Forall2 rel next (map view zs).
Proof.
  revert xs zs selected. induction ys as [|y ys ih]; intros xs zs selected old same dest step.
  - inversion old; subst. destruct dest as [empty|[i [z [_ hit]]]].
    + exists []. split; [destruct selected as [[|i]|]; unfold update, absent; now rewrite empty|].
      destruct same as [len _]. destruct zs; [constructor|discriminate].
    + now destruct i.
  - destruct selected as [[|i]|].
    + inversion old as [|x l xs' tail head rest]; subst.
      destruct (step 0 x y eq_refl eq_refl head) as [u [v [written [hit related]]]].
      destruct zs as [|z zs]; [discriminate|]. injection hit as ->.
      exists (u :: xs'). split; [cbn [update]; now rewrite written|].
      constructor; [exact related|]. eapply unchanged; [exact rest|].
      destruct same as [len other]. split; [now injection len|].
      intros j t _ at_j. apply (other (S j)); [discriminate|exact at_j].
    + inversion old as [|x l xs' tail head rest]; subst.
      destruct same as [len other]. destruct zs as [|z zs]; [discriminate|].
      pose proof (other 0 y ltac:(discriminate) eq_refl) as at_zero. injection at_zero as ->.
      destruct (ih xs' zs (Some i) rest) as [next [written related]].
      * split; [now injection len|]. intros j t ne hit.
        apply (other (S j)); [congruence|exact hit].
      * destruct dest as [empty|[j [t [eq hit]]]]; [now left|].
        injection eq as <-. right. exists i, t. auto.
      * intros j a b eq. injection eq as <-. apply (step (S i) a b eq_refl).
      * exists (x :: next). split; [cbn [update]; now rewrite written|]. now constructor.
    + destruct dest as [empty|[i [z [bad _]]]]; [|discriminate].
      exists xs. split; [destruct xs; cbn [update]; unfold absent; now rewrite empty|].
      eapply unchanged; eassumption.
Qed.
End Update.

(* Track only observations available before a start function runs.
   The table history is partitioned by defining table. Each imported
   address refers back to the same history, even after re-export. *)
Definition image := (nat * pages_type)%type.
Definition history := (nat * nat * list entry_type)%type.
Definition memory_agrees (m : image) flat :=
  fst m = length flat /\ fst m <= 2 ^ 32 /\ same_bytes (snd m) flat.
Definition table_agrees bases (t : history) slots :=
  snd (fst t) = length slots /\ same_table bases (fst (fst t)) (snd t) slots.

Record state := State {
  globals : list nat;
  memories : list image;
  histories : list history
}.
Definition agrees bases st s :=
  globals st = words s /\
  Forall2 memory_agrees (memories st) (buffers s) /\
  Forall2 (table_agrees bases) (histories st) (tables s).

Record request := Request {
  name : list nat;
  source : decoded;
  sections : remaining;
  global_refs : list R.global_ref;
  functions : list (nat * nat);
  memory_addrs : list nat;
  table_addrs : list nat
}.

Definition imports_at bases r vs :=
  map R.slot (global_refs r) = GlobalValues.imports vs /\
  F.imports_at bases (functions r) vs /\
  memory_addrs r = map (fun '(Mk_memidx a) => a) (ext_mems vs) /\
  table_addrs r = map (fun '(Mk_tableidx a) => a) (ext_tabs vs).

Definition new_memory m : image := (65536 * N.to_nat (lim_min m), []).
Definition new_table id t : history :=
  (id, N.to_nat (lim_min (tt_limits (modtab_type t))), []).

Definition data_write r old (m : image) :=
  option_map (fun items => (fst m, commit (snd m) items))
    (place value (global_refs r) old (fst m) true (data (sections r))).
Definition element_write id r old (t : history) :=
  option_map (fun items =>
    (fst t, snd t ++ map (segment id (functions r) (fst (fst t))) items))
    (place value (global_refs r) old (snd (fst t)) false (elements (sections r))).

Definition select (imports : list nat) base count :=
  nth_error (imports ++ seq.iota base count) 0.
Definition load_memories r st :=
  let locals := mems (source r) in
  update (data_write r (globals st)) (data (sections r))
    (select (memory_addrs r) (length (memories st)) (length locals))
    (memories st ++ map new_memory locals).
Definition load_tables id r st :=
  let locals := tabs (source r) in
  update (element_write id r (globals st)) (elements (sections r))
    (select (table_addrs r) (length (histories st)) (length locals))
    (histories st ++ map (new_table id) locals).
Definition load id r st :=
  match R.globals value (global_refs r) (globals st) (length (globals st)) (variables (source r)),
        load_memories r st, load_tables id r st with
  | Some (_, xs), Some ms, Some ts => Some (State (globals st ++ xs) ms ts)
  | _, _, _ => None
  end.

Lemma size_bound n : n <= 65536 -> 65536 * n <= 2 ^ 32.
Proof.
  intros bound. replace (2 ^ 32) with (65536 * 65536).
  - now apply Nat.mul_le_mono_l.
  - change (2 ^ 16 * 2 ^ 16 = 2 ^ (16 + 16)). symmetry. apply Nat.pow_add_r.
Qed.

Lemma fresh_memories ms :
  Forall (fun m => N.to_nat (lim_min m) <= 65536) ms ->
  Forall2 memory_agrees (map new_memory ms) (map initial_bytes ms).
Proof.
  intros bound. induction bound as [|m ms size rest ih]; [constructor|].
  constructor; [|exact ih]. unfold memory_agrees, new_memory, initial_bytes.
  cbn [fst snd]. rewrite repeat_length. split; [reflexivity|].
  split; [now apply size_bound|]. intros i inside. rewrite nth_repeat.
  unfold read_byte, get_or. destruct (i / 65536), (i mod 65536); reflexivity.
Qed.

Lemma fresh_tables bases id ts :
  Forall2 (table_agrees bases) (map (new_table id) ts) (map initial_slots ts).
Proof.
  induction ts as [|t ts ih]; [constructor|]. constructor; [|exact ih].
  unfold table_agrees, new_table, initial_slots. cbn [fst snd].
  rewrite repeat_length. split; [reflexivity|]. intros i inside. rewrite nth_repeat. exact I.
Qed.

Lemma keep_tables bases base ts slots :
  Forall2 (table_agrees bases) ts slots ->
  Forall2 (table_agrees (bases ++ [base])) ts slots.
Proof.
  intros ok. induction ok as [|t slot ts slots [size same] rest ih]; [constructor|].
  constructor; [split; [exact size|now apply extended_table]|exact ih].
Qed.

Lemma replay_step bases st s r wasm vs final inst exps :
  agrees bases st s -> imports_at bases r vs ->
  mod_mems wasm = mems (source r) -> mod_tables wasm = tabs (source r) ->
  Forall (fun m => N.to_nat (lim_min m) <= 65536) (mems (source r)) ->
  effects s wasm vs (variables (source r)) (elements (sections r)) (data (sections r))
    final inst exps ->
  exists next, load (length bases) r st = Some next /\
    agrees (bases ++ [length (s_funcs s)]) next final.
Proof.
  intros [gs [memory_ok table_ok]] [refs [funcs [mem_imports tab_imports]]] ms ts small.
  intros [values [allocated [alloc [old_mems [old_tabs
    [[other_mems other_tabs] [[dest_m dest_t] [targets init]]]]]]]].
  destruct (R.layout _ _ _ _ _ _ _ alloc) as [_ [mem_addr tab_addr]].
  rewrite ms, <- mem_imports in mem_addr. rewrite ts, <- tab_imports in tab_addr.
  specialize (targets bases (functions r) funcs).
  destruct (init (global_refs r) refs) as [new_refs [xs [made [_ [final_words [mem_result tab_result]]]]]].
  assert (exists result, load_memories r st = Some result /\
    Forall2 memory_agrees result (buffers final)) as [images [written bytes_ok]].
  { unfold load_memories. cbn zeta. unfold select.
    pose proof (paired_length _ _ _ memory_ok) as count. unfold buffers in count.
    rewrite map_length in count. rewrite count, gs.
    replace (memory_addrs r ++ seq.iota (length (s_mems s)) (length (mems (source r))))
      with (inst_memory inst) by exact mem_addr.
    eapply (update_agrees (fun mem => map octet (contents mem)) memory_agrees _ _ _ (s_mems allocated)).
    - fold (buffers allocated).
      rewrite old_mems, ms. apply Forall2_app; [exact memory_ok|now apply fresh_memories].
    - exact other_mems.
    - exact dest_m.
    - intros i [size pages] mem addr hit [len [bound same]].
      cbn [fst snd] in len, bound, same. rewrite map_length in len. subst size.
      destruct (mem_result i mem addr hit bound)
        as [result [writes [placed [found [_ [size same']]]]]].
      specialize (same' pages same).
      exists (length (contents mem), commit pages writes), result.
      split. { exact (f_equal (option_map (fun items =>
        (length (contents mem), commit pages items))) placed). }
      split; [exact found|]. unfold memory_agrees. cbn [fst snd].
      rewrite map_length. auto. }
  assert (exists result, load_tables (length bases) r st = Some result /\
    Forall2 (table_agrees (bases ++ [length (s_funcs s)])) result (tables final))
    as [entries [installed slots_ok]].
  { unfold load_tables. cbn zeta. unfold select.
    pose proof (paired_length _ _ _ table_ok) as count. unfold tables in count.
    rewrite map_length in count. rewrite count, gs.
    replace (table_addrs r ++ seq.iota (length (s_tables s)) (length (tabs (source r))))
      with (inst_tab inst) by exact tab_addr.
    eapply (update_agrees table_data (table_agrees (bases ++ [length (s_funcs s)])) _ _ _ (s_tables allocated)).
    - fold (tables allocated).
      rewrite old_tabs, ts. apply Forall2_app; [now apply keep_tables|apply fresh_tables].
    - exact other_tabs.
    - exact dest_t.
    - intros i [[owner size] entries] tab addr hit [len same].
      cbn [fst snd] in len, same. subst size.
      destruct (tab_result i tab addr hit) as [result [writes [placed [found [_ read]]]]].
      destruct (read _ _ _ _ _ targets same) as [size same'].
      exists (owner, length (table_data tab),
        entries ++ map (segment (length bases) (functions r) owner) writes), result.
      split. { exact (f_equal (option_map (fun items => (owner, length (table_data tab),
        entries ++ map (segment (length bases) (functions r) owner) items))) placed). }
      split; [exact found|]. unfold table_agrees. cbn [fst snd]. auto. }
  exists (State (globals st ++ xs) images entries).
  split.
  - unfold load. rewrite written, installed. rewrite <- gs in made. now rewrite made.
  - unfold agrees. cbn [globals memories histories]. rewrite gs. auto.
Qed.

Lemma decoded_limits check input m x :
  decode check (bytes input) = Some (m,x) ->
  Forall (fun mem => N.to_nat (lim_min mem) <= 65536) (mems m).
Proof.
  intros decoded. destruct (project_sections _ _ _ _ decoded) as [ok _].
  apply context_from_bytes in ok.
  destruct ok as [xs [tfs [fts [fs [defs [exts [gs [_ [[_ [_ [read _]]] _]]]]]]]]].
  destruct (unique_resource _ _ _ _ read) as [_ typed].
  unfold mems. destruct (memory m) as [[i|lo hi|lo hi|t w]|]; try constructor;
    inversion typed as [|d ds [kind [form checked]]]; try discriminate.
  - change (N.to_nat (N.of_nat lo) <= 65536). rewrite Nat2N.id.
    exact (proj1 (proj2 (memory_valid _ _ _ form checked))).
  - constructor.
Qed.

(* Choose the WasmCert modules once, before seeing any provider registry
   or store. The only link-specific inputs to replay are the addresses
   of imports. A module with a start function would need an extra step. *)
Definition decoded_request check input r :=
  decode check (bytes input) = Some (source r, sections r).
Definition corresponding r wasm :=
  let m := source r in
  let x := sections r in
  Forall (fun mem => N.to_nat (lim_min mem) <= 65536) (mems m) /\
  exists ts fs gs fts defs ins es ds outs,
    wasm = build m ts fs gs es ds x /\
    signatures m = map I.tags_of ts /\
    I.declarations fs fts = declarations m /\
    gather_m_f_types ts fs = Some fts /\
    module_imports_typer ts (imported m) = Some ins /\
    bodies m = map flatten defs /\ Forall2 same_function defs fs /\
    Forall2 (ModuleContext.corresponds (ext_t_globs ins)) (variables m) gs /\
    Forall2 (element_match (ext_t_globs ins)) (elements x) es /\
    Forall2 (data_match (ext_t_globs ins)) (data x) ds /\
    checked wasm (seq.all (validate ts fs gs (imported m) (tabs m) (mems m) fts) defs) ins outs.

Lemma pair_modules check inputs rs :
  Forall2 (decoded_request check) inputs rs ->
  exists modules, Forall2 corresponding rs modules.
Proof.
  intros decoded. induction decoded as [|input r inputs rs first rest [modules ih]].
  - exists []. constructor.
  - unfold decoded_request in first.
    destruct (module_validation _ _ _ _ first) as
      [ts [fs [gs [fts [defs [ins [es [ds [outs
        [tags [decls [types [imports [code [funcs [gm [em [dm [_ typed]]]]]]]]]]]]]]]]]]].
    exists (build (source r) ts fs gs es ds (sections r) :: modules). constructor; [|exact ih].
    split; [eapply decoded_limits; exact first|].
    exists ts,fs,gs,fts,defs,ins,es,ds,outs. repeat (split; [assumption || reflexivity|]).
    exact typed.
Qed.

Lemma pair_effects r wasm s vs final inst exps :
  corresponding r wasm ->
  interp_instantiate s wasm vs = Some (final,inst,exps,None) ->
  mod_mems wasm = mems (source r) /\ mod_tables wasm = tabs (source r) /\
  Forall (fun m => N.to_nat (lim_min m) <= 65536) (mems (source r)) /\
  effects s wasm vs (variables (source r)) (elements (sections r)) (data (sections r))
    final inst exps.
Proof.
  intros [small [ts [fs [gs [fts [defs [ins [es [ds [outs
    [-> [_ [_ [_ [_ [_ [_ [gm [em [dm [typed _]]]]]]]]]]]]]]]]]]]]] done.
  do 2 (split; [reflexivity|]). split; [exact small|].
  destruct (seq.all (validate ts fs gs (imported (source r)) (tabs (source r))
    (mems (source r)) fts) defs).
  - eapply successful; [exact typed|exact gm|exact em|exact dm|exact done].
  - unfold interp_instantiate in done. now rewrite typed in done.
Qed.

Fixpoint replay id rs st :=
  match rs with
  | [] => Some st
  | r :: rest =>
    match load id r st with
    | Some next => replay (S id) rest next
    | None => None
    end
  end.

Inductive links : list provider -> list nat -> store_record -> list request ->
    list module -> list nat -> store_record -> Prop :=
| done all bases s : links all bases s [] [] bases s
| more all bases s r wasm vs mid inst exps rs modules final_bases final :
    addresses all (linked (source r)) = Some vs ->
    imports_at bases r vs ->
    interp_instantiate s wasm vs = Some (mid,inst,exps,None) ->
    links (all ++ [Provider (name r) exps]) (bases ++ [length (s_funcs s)])
      mid rs modules final_bases final ->
    links all bases s (r :: rs) (wasm :: modules) final_bases final.

Lemma replay_agrees all bases s rs modules final_bases final :
  links all bases s rs modules final_bases final ->
  Forall2 corresponding rs modules ->
  forall st, agrees bases st s ->
    exists result, replay (length bases) rs st = Some result /\ agrees final_bases result final.
Proof.
  intros run. induction run as
    [all bases s|all bases s r wasm vs mid inst exps rs modules final_bases final
      resolved imported ok rest ih]; intros pairs st same.
  - exists st. auto.
  - inversion pairs as [|? ? ? ? first paired]; subst.
    destruct (pair_effects _ _ _ _ _ _ _ first ok) as [ms [ts [small init]]].
    destruct (replay_step _ _ _ _ _ _ _ _ _ same imported ms ts small init)
      as [next [loaded after]].
    destruct (ih paired next after) as [result [steps agree]].
    exists result. split; [|exact agree]. cbn [replay]. rewrite loaded.
    rewrite app_length, Nat.add_1_r in steps. exact steps.
Qed.

Theorem linked_stores check inputs rs :
  Forall2 (decoded_request check) inputs rs ->
  exists modules, Forall2 corresponding rs modules /\
    forall bases final, links [] [] empty_store_record rs modules bases final ->
      exists result, replay 0 rs (State [] [] []) = Some result /\ agrees bases result final.
Proof.
  intros decoded. destruct (pair_modules _ _ _ decoded) as [modules paired].
  exists modules. split; [exact paired|]. intros bases final run.
  apply (replay_agrees _ _ _ _ _ _ _ run paired). repeat split; constructor.
Qed.

Print Assumptions linked_stores.
