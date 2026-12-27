(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith NArith Lia.
From Wasm Require Import datatypes operations interpreter_func instantiation_func.
From Proof Require Import IndexDecoding FunctionBridge BodyStream ContextDecoding
  SegmentPlacement StoreViews OffsetEvaluation HostExecution MeteredCalls
  EntryExecution CallExecution LinkedExecution.
From Wasm Require interp_instantiate_sound.
From Proof Require SharedStore ModuleExecution RuntimeImports Initialization StateAccess StoreEffects.
Import ListNotations interpreter_func.EmptyHost.
Module I := Initialization.
Module B := RuntimeImports.
Module A := ImportResolution.ResourceAddresses.
Local Opaque Nat.pow Nat.div Nat.modulo.

(* LinkedStores applies a placement to the selected store entry.
   The runtime first reads the entry, then replaces it or appends a
   fresh one. Compare those two operations for every old store. *)
Section Update.
Context {T : Type}.
Variable write : T -> option T.
Variable parts : list ModuleValidation.chunk.

Lemma modify xs i x ys :
  nth_error xs i = Some x ->
  L.update write parts (Some i) xs = Some ys ->
  exists y, write x = Some y /\ ys = set xs i y.
Proof.
  revert i ys. induction xs as [|a xs ih]; intros [|i] ys hit placed; try discriminate.
  - injection hit as <-. cbn [L.update] in placed.
    destruct (write a) as [v|]; [|discriminate]. injection placed as <-. now exists v.
  - cbn [L.update] in placed. destruct (L.update _ _ _ _) as [tail|] eqn:next; [|discriminate].
    injection placed as <-. destruct (ih i tail hit next) as (v & changed & ->). now exists v.
Qed.

Lemma fresh xs x ys :
  L.update write parts (Some (length xs)) (xs ++ [x]) = Some ys ->
  exists y, write x = Some y /\ ys = xs ++ [y].
Proof.
  intros placed.
  destruct (modify (xs ++ [x]) (length xs) x _ ltac:(now rewrite nth_error_app2,Nat.sub_diag by lia) placed)
    as (y & changed & ->).
  exists y. split; [exact changed|]. clear placed.
  induction xs; [reflexivity|]. cbn [length app set]. now rewrite IHxs.
Qed.

Lemma absent xs ys :
  L.update write parts None xs = Some ys -> parts = [] /\ ys = xs.
Proof.
  destruct xs; cbn [L.update]; unfold L.absent; destruct parts; [now intros [= <-]|discriminate|now intros [= <-]|discriminate].
Qed.
End Update.

Lemma same_header {T U} (ms : list (T*U)) i m updated :
  nth_error ms i = Some m -> fst updated = fst m ->
  map fst (set ms i updated) = map fst ms.
Proof.
  intros hit same. rewrite StateAccess.project_set,same.
  revert i hit. induction ms as [|x ms ih]; intros [|i] hit; try discriminate.
  - injection hit as <-. reflexivity.
  - cbn [map set]. now rewrite (ih i hit).
Qed.

Definition headers (d : option desc) : list (nat * nat) :=
  match d with
  | Some (Memory n hi) => [(n,I.ceiling hi)]
  | _ => []
  end.

Definition memory_ref n imported d : option A.memory_ref :=
  match d with Some (Memory _ hi) => Some (n,hi) | _ => imported end.

Lemma memory_projection s history bases w r b images :
  L.agrees bases (StateAccess.view s history) w ->
  B.bound w history r b ->
  L.load_memories r (StateAccess.view s history) = Some images ->
  let d := ModuleContext.memory (L.source (L.input r)) in
  let ms := memories s in
  exists next,
    A.memory I.image set (memory b) d ms (global_refs b) (globals s)
      (ModuleValidation.data (L.sections (L.input r))) =
      Some (memory_ref (length ms) (memory b) d,next) /\
    map StateAccess.image next = images /\ map fst next = map fst ms ++ headers d.
Proof.
  intros paired (_ & variables & _ & choice).
  unfold L.load_memories,L.select,ModuleValidation.mems.
  cbn [StateAccess.view L.memories L.globals]. rewrite variables.
  remember (ModuleContext.memory (L.source (L.input r))) as d.
  destruct (L.memory_addrs r) as [|k [|j rest]]; cbn [B.choice] in choice; [| |contradiction].
  - rewrite choice. destruct d as [[i|lo hi|lo hi|tag mut]|].
    1,2,4,5: rewrite app_nil_r; intros placed;
      apply absent in placed as [empty ->]; exists (memories s); cbn [headers]; rewrite empty,!app_nil_r; repeat split.
    intros placed. destruct (fresh _ _ (map StateAccess.image (memories s)) (L.new_memory (limits_of lo hi)) _ placed) as (y & written & ->).
    unfold L.data_write,L.new_memory in written.
    cbn [lim_min limits_of fst snd] in written. rewrite Nat2N.id,Nat.mul_comm in written.
    destruct (place _ _ _ _ _ _) as [writes|] eqn:put; [|discriminate].
    injection written as <-. exists (memories s ++ [(lo,I.ceiling hi,commit [] writes)]).
    split.
    + unfold A.memory,I.image. cbn [fst snd]. match goal with
      | |- context [place ?f ?g ?h ?n ?d ?p] => change (place f g h n d p = Some writes) in put
      end. now rewrite put.
    + now rewrite !map_app.
  - destruct choice as [-> (mem & hit & ref)]. rewrite ref. intros placed.
    destruct (B.current _ _ _ _ _ _ paired hit) as (m & at_k & _).
    rewrite lookup in at_k.
    rewrite !app_nil_r in placed.
    destruct (modify _ _ (map StateAccess.image (memories s)) k (StateAccess.image m) _ ltac:(now rewrite nth_error_map,at_k) placed)
      as (y & written & ->).
    unfold L.data_write,StateAccess.image in written. cbn [fst snd] in written.
    destruct (place _ _ _ _ _ _) as [writes|] eqn:put; [|discriminate].
    injection written as <-. exists (set (memories s) k (fst m,commit (snd m) writes)).
    split.
    + unfold A.memory. cbn [fst]. change (@nth_error A.linear (memories s) k = Some m) in at_k. rewrite at_k. unfold I.image.
      change (place value (L.global_refs r) (globals s) (fst (fst m) * 65536) true
        (ModuleValidation.data (L.sections (L.input r))) = Some writes) in put.
      rewrite put. now destruct m as [[n hi] bytes].
    + split.
      * rewrite StateAccess.project_set. now destruct m as [[n hi] bytes].
      * cbn [headers]. rewrite app_nil_r. exact (same_header _ _ _ (fst m,commit (snd m) writes) at_k eq_refl).
Qed.

(* Every row of the global entry log must address a typed function of
   this program. This excludes spurious flattened addresses that happen
   to overlap the next module's function range. *)
Definition known (p : program) addr := exists a tf, p addr a tf.
Definition targets p id fs (parts : list ModuleValidation.chunk) :=
  Forall (fun part => Forall (fun i => known p (F.address id fs i)) (snd part)) parts.

Definition owner_id (h : L.history) := fst (fst h).
Definition tracks (p : program) id entries (h : L.history) :=
  let '(owner,size,rows) := h in owner < id /\
  forall k, table_lookup entries owner k None = table_lookup rows owner k None /\
    I.slot_ok (known p) size k (table_lookup rows owner k None).
Record aligned p id entries history : Prop := {
  unique : NoDup (map owner_id history);
  recorded : Forall (tracks p id entries) history;
  unused : forall other k, id <= other -> table_lookup entries other k None = None
}.

Lemma weaken p q id entries history :
  extends p q -> aligned p id entries history ->
  aligned q id entries history.
Proof.
  intros more [distinct stored future]. constructor; [assumption| |intros; apply future; lia].
  apply Forall_forall. intros [[owner size] rows] member.
  apply Forall_forall with (x:=(owner,size,rows)) in stored; [|assumption].
  destruct stored as [prior lookup]. split; [lia|]. intros k.
  destruct (lookup k) as [same good]. split; [exact same|].
  destruct (table_lookup rows owner k None); [|exact I]. destruct good as (small & a & tf & known).
  split; [exact small|]. exists a,tf. now apply more.
Qed.

Lemma later p id entries history :
  aligned p id entries history -> aligned p (S id) entries history.
Proof.
  intros [distinct stored future]. constructor; [assumption| |intros; apply future; lia].
  apply Forall_forall. intros [[owner size] rows] member.
  destruct (proj1 (Forall_forall _ _) stored _ member) as [prior lookup]. split; [lia|exact lookup].
Qed.

Lemma unaffected p id owner entries history module_id fs writes :
  Forall (tracks p id entries) history -> ~ In owner (map owner_id history) ->
  Forall (tracks p id (entries ++ map (segment module_id fs owner) writes)) history.
Proof.
  intros all different. apply Forall_forall. intros [[other size] rows] member.
  apply Forall_forall with (x:=(other,size,rows)) in all; [|assumption].
  destruct all as [prior lookup]. split; [exact prior|]. intros k.
  rewrite other_table; [apply lookup|]. intros ->. apply different.
  exact (in_map owner_id _ _ member).
Qed.

Lemma replaced p id entries history i owner size rows refs old parts writes fs :
  aligned p id entries history ->
  nth_error history i = Some (owner,size,rows) ->
  place value refs old size false parts = Some writes ->
  targets p id fs parts ->
  let extra := map (segment id fs owner) writes in
  aligned p id (entries ++ extra) (set history i (owner,size,rows ++ extra)).
Proof.
  intros [distinct stored future] hit placed names extra.
  destruct (nth_error_split _ _ hit) as (xs & ys & -> & len). subst i.
  assert (forall (ls : list L.history) v,
    set (ls ++ (owner,size,rows) :: ys) (length ls) v = ls ++ v :: ys) as replace.
  { intros ls v. induction ls; [reflexivity|]. cbn [app length set]. now rewrite IHls. }
  rewrite replace. rewrite map_app in distinct. cbn [map owner_id fst] in distinct.
  pose proof (NoDup_remove_2 _ _ _ distinct) as separate.
  apply Forall_app in stored as [before tail].
  inversion tail as [|? ? current after]; subst. destruct current as [prior lookup].
  constructor.
  - rewrite map_app. exact distinct.
  - apply Forall_app. split.
    + apply unaffected; [assumption|]. intros member. apply separate. apply in_or_app. now left.
    + constructor.
      * split; [exact prior|]. intros k. destruct (lookup k) as [eq good].
        rewrite !lookup_app,eq. split; [reflexivity|].
        eapply I.valid_lookup; [exact placed|exact names|intros j h; exact h|exact good].
      * apply unaffected; [assumption|]. intros member. apply separate. apply in_or_app. now right.
  - intros other k high. unfold extra. rewrite other_table by lia. now apply future.
Qed.

Lemma created p id entries history size refs old parts writes fs :
  aligned p id entries history ->
  place value refs old size false parts = Some writes ->
  targets p id fs parts ->
  let extra := map (segment id fs id) writes in
  aligned p (S id) (entries ++ extra) (history ++ [(id,size,extra)]).
Proof.
  intros before placed names extra.
  destruct (later _ _ _ _ before) as [distinct stored future].
  assert (~ In id (map owner_id history)) as fresh.
  { intros present. apply in_map_iff in present as ([[owner n] ls] & eq & member).
    destruct (proj1 (Forall_forall _ _) (recorded _ _ _ _ before) _ member) as [prior _].
    change (owner = id) in eq. lia. }
  constructor.
  - rewrite map_app. cbn [map owner_id fst].
    rewrite <- (rev_involutive (map owner_id history ++ [id])). apply NoDup_rev. rewrite rev_app_distr. cbn [rev app].
    constructor; [now rewrite <- in_rev|now apply NoDup_rev].
  - apply Forall_app. split; [now apply unaffected|].
    constructor; [|constructor]. split; [lia|]. intros k.
    rewrite lookup_app,(unused _ _ _ _ before id k (Nat.le_refl id)). split; [reflexivity|].
    eapply I.valid_lookup; [exact placed|exact names|intros j h; exact h|exact I].
  - intros other k high. unfold extra. rewrite other_table by lia. now apply future.
Qed.

Definition table_headers (id : nat) d : list (nat * nat) :=
  match d with Some (Table size _) => [(id,size)] | _ => [] end.

Lemma table_projection s history id w r b result p q :
  aligned p id (entries s) history -> extends p q ->
  B.bound w history r b ->
  targets q id (L.functions r) (ModuleValidation.elements (L.sections (L.input r))) ->
  L.load_tables id r (StateAccess.view s history) = Some result ->
  let d := ModuleContext.table (L.source (L.input r)) in
  exists parts,
    I.entries id (functions b) (global_refs b) (globals s) (A.table id (table b) d)
      (ModuleValidation.elements (L.sections (L.input r))) = Some parts /\
    aligned q (S id) (entries s ++ parts) result /\
    map fst result = map fst history ++ table_headers id d.
Proof.
  intros previous more (functions & variables & choice & _) names.
  pose proof (weaken _ _ _ _ _ more previous) as prior.
  unfold L.load_tables,L.select,ModuleValidation.tabs.
  cbn [StateAccess.view L.histories L.globals]. rewrite functions,variables.
  remember (ModuleContext.table (L.source (L.input r))) as d.
  destruct (L.table_addrs r) as [|k [|j rest]]; cbn [B.choice] in choice; [| |contradiction].
  - rewrite choice. destruct d as [[i|lo hi|lo hi|tag mut]|].
    1,3,4,5: rewrite app_nil_r; intros placed;
      apply absent in placed as [empty ->]; exists []; cbn [table_headers]; rewrite empty,!app_nil_r;
      split; [reflexivity|]; split; [exact (later _ _ _ _ prior)|reflexivity].
    intros placed. destruct (fresh _ _ history (L.new_table id (Build_module_table (table_of lo hi))) _ placed)
      as (y & written & ->).
    unfold L.element_write,L.new_table in written.
    cbn [lim_min table_of modtab_type tt_limits limits_of fst snd] in written.
    rewrite Nat2N.id in written.
    destruct (place _ _ _ _ _ _) as [writes|] eqn:put; [|discriminate].
    injection written as <-. exists (map (segment id (L.functions r) id) writes).
    split; [cbn [A.table I.entries]; now rewrite put|]. split; [|now rewrite map_app].
    exact (created _ _ _ _ _ _ _ _ _ _ prior put names).
  - destruct choice as [-> (tab & owner & rows & hit & selected & ref)]. rewrite ref. intros placed.
    rewrite !app_nil_r in placed.
    destruct (modify _ _ _ _ _ _ selected placed) as (y & written & ->).
    unfold L.element_write in written. cbn [fst snd] in written.
    destruct (place _ _ _ _ _ _) as [writes|] eqn:put; [|discriminate].
    injection written as <-. exists (map (segment id (L.functions r) owner) writes).
    split; [cbn [A.table I.entries]; now rewrite put|]. split.
    + apply later. exact (replaced _ _ _ _ _ _ _ _ _ _ _ _ _ prior selected put names).
    + cbn [table_headers]. rewrite app_nil_r.
      eapply same_header; [exact selected|reflexivity].
Qed.

Definition reserved s remaining :=
  shared (memories s) remaining (globals s) (entries s) (output s).

Record allocation id r b s history next out t : Prop := {
  made : I.initialize id b s (L.source (L.input r)) (L.sections (L.input r)) = Some (out,t);
  view : StateAccess.view t (L.histories next) = next;
  memory_headers : map fst (memories t) =
    map fst (memories s) ++ headers (ModuleContext.memory (L.source (L.input r)));
  tables : map fst (L.histories next) =
    map fst (history : list L.history) ++ table_headers id (ModuleContext.table (L.source (L.input r)));
  same_pages : pages_left t = pages_left s;
  channel : output t = output s;
  code_refs : functions out = L.functions r;
  globals_at : exists gs xs, A.globals value (L.global_refs r) (globals s) (length (globals s))
    (ModuleContext.variables (L.source (L.input r))) = Some (gs,xs) /\
    global_refs out = L.global_refs r ++ gs;
  array_at : table out = A.table id (table b) (ModuleContext.table (L.source (L.input r)));
  buffer_at : memory out = memory_ref (length (memories s)) (memory b)
    (ModuleContext.memory (L.source (L.input r)))
}.

Lemma project bases s history w r b id next p q :
  L.agrees bases (StateAccess.view s history) w ->
  aligned p id (entries s) history -> extends p q ->
  B.bound w history r b ->
  targets q id (L.functions r) (ModuleValidation.elements (L.sections (L.input r))) ->
  L.load id r (StateAccess.view s history) = Some next ->
  exists out t, allocation id r b s history next out t /\
    aligned q (S id) (entries t) (L.histories next).
Proof.
  intros paired previous more binding names loaded.
  unfold L.load in loaded. cbn [L.globals StateAccess.view] in loaded.
  destruct (A.globals _ _ _ _ _) as [[gs xs]|] eqn:created; [|discriminate].
  destruct (L.load_memories _ _) as [ms|] eqn:buffers; [|discriminate].
  destruct (L.load_tables _ _ _) as [ts|] eqn:tables; [|discriminate].
  injection loaded as <-.
  destruct (memory_projection _ _ _ _ _ _ _ paired binding buffers) as (updated & memory & images & header).
  destruct (table_projection _ _ _ _ _ _ _ _ _ previous more binding names tables)
    as (parts & tab & aligned & sizes).
  destruct binding as [functions [globals slots]].
  eexists. eexists. split.
  - constructor.
    + rewrite globals in tab,memory. unfold I.initialize. rewrite globals,created,tab,memory. reflexivity.
    + unfold StateAccess.view. cbn [HostExecution.globals memories L.histories].
      now rewrite images.
    + exact header.
    + exact sizes.
    + reflexivity.
    + reflexivity.
    + exact functions.
    + exists gs,xs. split; [exact created|reflexivity].
    + reflexivity.
    + reflexivity.
  - exact aligned.
Qed.

(* Aliased data writes preserve both the current page count and the
   maximum. Only a new definition can increase the pages in use. *)
Lemma page_count (ms : list linear) :
  StoreEffects.allocated ms = fold_right Nat.add 0 (map fst (map fst ms)).
Proof.
  induction ms as [|m ms ih]; [reflexivity|].
  cbn [map StoreEffects.allocated fold_right]. now rewrite ih.
Qed.

Lemma charge s t d :
  map fst (memories t) = map fst (memories s) ++ headers d ->
  I.pages d <= pages_left s ->
  StoreEffects.budget (reserved t (pages_left s - I.pages d)) = StoreEffects.budget s.
Proof.
  intros header enough. unfold StoreEffects.budget. cbn [reserved memories pages_left].
  rewrite !page_count,header,map_app,fold_right_app.
  assert (forall xs, fold_right Nat.add (I.pages d) xs =
    fold_right Nat.add 0 xs + I.pages d) as total.
  { induction xs as [|x xs ih]; cbn [fold_right]; [reflexivity|now rewrite ih,Nat.add_assoc]. }
  replace (fold_right Nat.add 0 (map fst (headers d))) with (I.pages d).
  - rewrite total. lia.
  - destruct d as [[i|lo hi|lo hi|tag mut]|]; try reflexivity.
    cbn [map headers I.pages fst fold_right]. now rewrite Nat.add_0_r.
Qed.

Lemma limited all s d :
  pages_left s < I.pages (ModuleContext.memory (L.source d)) -> B.install all s d = None.
Proof.
  intros short. unfold B.install,I.budget,cond,ltb. rewrite (proj2 (Nat.ltb_lt _ _) short).
  now destruct (B.imports _ _ _).
Qed.

Theorem install all s r b history next out t :
  B.imports all s (L.input r) = Some b ->
  allocation (length all) r b s history next out t ->
  let d := L.input r in
  let cost := I.pages (ModuleContext.memory (L.source d)) in
  let final := reserved t (pages_left s - cost) in
  cost <= pages_left s ->
  B.install all s d = Some (all ++ [guest (L.name d) (L.source d) (L.sections d) out],final) /\
  StoreEffects.budget final = StoreEffects.budget s /\
  StateAccess.view final (L.histories next) = next /\ output final = output s.
Proof.
  intros resolved [initialized projection header tables _ channel _ _ _ _] d cost final enough.
  split.
  - unfold cost,d in enough. unfold B.install,d,I.budget,cond,ltb. rewrite resolved,(proj2 (Nat.ltb_ge _ _) enough),initialized.
    reflexivity.
  - split; [now apply charge|]. exact (conj projection channel).
Qed.

Definition table_bound w history m owner :=
  match inst_tab owner with
  | [] => table (refs m) = None
  | k :: _ => B.array w history k (table (refs m))
  end.

Lemma connect bases s history w p id m owner :
  L.agrees bases (StateAccess.view s history) w ->
  aligned p id (entries s) history -> indexed bases w p ->
  table_bound w history m owner ->
  forall c, let k := Wasm_int.nat_of_uint i32m c in
    let element := CallDispatch.element (MemoryExecution.layout w) (Build_frame [] owner) c in
    match table_entry s m k with
    | None => element = None
    | Some addr => exists a tf, element = Some a /\ p addr a tf
    end.
Proof.
  intros stores placed indexed. unfold table_bound,table_entry.
  destruct (inst_tab owner) as [|i rest] eqn:bound.
  - intros absent c. unfold CallDispatch.element. cbn [f_inst]. now rewrite absent,bound.
  - intros (tab & owner_id & rows & actual & hit & ref) c.
    pose proof (CallDispatch.history_lookup _ _ _ (Build_frame [] owner) c i owner_id (tab_size tab)
      rows stores ltac:(cbn [f_inst]; now rewrite bound) hit) as lookup.
    pose proof (proj1 (Forall_forall _ _) (recorded _ _ _ _ placed) _ (nth_error_In _ _ hit)) as recorded.
    pose (k := Wasm_int.nat_of_uint i32m c).
    destruct recorded as [_ match_rows]. destruct (match_rows k) as [same valid].
    cbn zeta in lookup |- *. fold k in lookup |- *. rewrite ref. cbn [fst]. rewrite same.
    destruct (table_lookup rows owner_id k None) as [addr|].
    + destruct valid as [inside (a & tf & known)]. rewrite (proj2 (Nat.ltb_lt _ _) inside) in lookup.
      exists a,tf. split; [|exact known]. unfold StoreViews.target in lookup.
      destruct (CallDispatch.element _ _ _) as [found|]; [|contradiction].
      rewrite (proj1 (indexed _ _ _ known)) in lookup. now symmetry.
    + destruct (Nat.ltb k (tab_size tab)); [|assumption].
      unfold StoreViews.target in lookup. destruct (CallDispatch.element _ _ _); [contradiction|reflexivity].
Qed.

Definition extend_code p id (w : store_record) wasm :=
  grow p id (length (s_funcs w))
    (match gather_m_f_types (mod_types wasm) (mod_funcs wasm) with
    | Some types => types | None => [] end).

Lemma gathered ts fs fts :
  gather_m_f_types ts fs = Some fts -> length fts = length fs.
Proof.
  unfold gather_m_f_types. rewrite <- list_extra.those_those0. revert fts.
  induction fs as [|f fs ih]; intros fts; [now intros [= <-]|].
  cbn [map list_extra.those0]. destruct (gather_m_f_type _ _); [|discriminate].
  destruct (list_extra.those0 _) as [xs|]; [|discriminate].
  intros [= <-]. cbn [length]. now rewrite (ih xs eq_refl).
Qed.

Lemma element_targets bases w env p r wasm vs u owner exports start id :
  visible p env -> indexed bases w p -> L.corresponding (L.input r) wasm ->
  E.bind env (L.input r) (ModuleContext.linked (L.source (L.input r))) = Some r ->
  L.imports_at bases r vs ->
  interp_instantiate w wasm vs = Some (u,owner,exports,start) ->
  targets (extend_code p id w wasm) id (L.functions r) (ModuleValidation.elements (L.sections (L.input r))).
Proof.
  intros fields index pair bound imports ran.
  destruct (L.pair_effects _ _ _ _ _ _ _ _ pair ran) as
    (_ & _ & _ & values & allocated & alloc & _).
  destruct pair as [_ (ts & fs & gs & fts & defs & ins & es & ds & outs &
    shape & _ & _ & gathered_types & _ & _ & _ & _ & elements & _ & checked)].
  destruct (checked_types _ _ _ _ _ _ _ _ _ _ checked ran) as [typed compatible].
  pose proof (checked_imports _ _ _ _ _ _ index (resolve _ _ _ _ _ fields bound)
    (proj1 (proj2 imports)) compatible) as checked_refs.
  pose proof (interp_instantiate_sound.interp_instantiate_imp_instantiate _ _ _ _ _ _ _ ran) as spec.
  destruct (ModuleExecution.instantiated _ _ _ _ _ _ _ spec) as (_ & addresses & _).
  subst wasm. cbn [ModuleValidation.build mod_funcs] in addresses.
  pose proof (resolve_indices _ id _ _ _ _ _ _ _ checked_refs addresses
      (gathered _ _ _ gathered_types)) as calls.
  pose proof (SharedStore.element_indices _ _ _ _ _ _ _ _ _ _ typed compatible alloc elements) as indices.
  rewrite (SharedStore.function_count _ _ _ _ _ _ _ _ compatible alloc) in indices.
  cbn [ModuleValidation.build mod_funcs] in indices.
  unfold extend_code. cbn [ModuleValidation.build mod_funcs mod_types]. rewrite gathered_types.
  unfold targets. apply Forall_forall. intros part member.
  pose proof (proj1 (Forall_forall _ _) indices _ member) as ids.
  apply Forall_forall. intros j present.
  pose proof (proj1 (Forall_forall _ _) ids _ present) as inside.
  rewrite <- (gathered _ _ _ gathered_types), <- app_length in inside.
  destruct (calls _ _ (nth_error_nth' _ (Tf [] []) inside)) as (a & _ & target).
  exists a. eexists. exact target.
Qed.

(* A successful reference instantiation determines the imports and
   placements. This comparison uses the runtime page quota separately. *)
Theorem from_bytes bases providers w env all p objects s history input d wasm vs u owner exports start :
  library bases providers w env (StateAccess.view s history) all p objects ->
  B.directory env all -> B.published w history env all ->
  closed all s w p true true -> aligned p (length all) (entries s) history ->
  binary input d wasm ->
  R.addresses providers (ModuleContext.linked (L.source d)) = Some vs ->
  interp_instantiate w wasm vs = Some (u,owner,exports,start) ->
  let id := length all in let q := extend_code p id w wasm in
  exists r next b,
    E.bind env d (ModuleContext.linked (L.source d)) = Some r /\ L.input r = d /\
    L.imports_at bases r vs /\ B.imports all s d = Some b /\ B.bound w history r b /\
    L.load id r (StateAccess.view s history) = Some next /\
    L.agrees (bases ++ [length (s_funcs w)]) next u /\
    StoreViews.target (bases ++ [length (s_funcs w)]) (E.start_target id r) start /\
    targets q id (L.functions r) (ModuleValidation.elements (L.sections d)) /\
    (let cost := I.pages (ModuleContext.memory (L.source d)) in
      if Nat.ltb (pages_left s) cost then B.install all s d = None
      else exists out t, allocation id r b s history next out t /\
        let final := reserved t (pages_left s - cost) in
        B.install all s d = Some (all ++ [guest (L.name d) (L.source d) (L.sections d) out],final) /\
        StoreEffects.budget final = StoreEffects.budget s /\
        StateAccess.view final (L.histories next) = next /\ output final = output s /\
        aligned q (S id) (entries final) (L.histories next)).
Proof.
  intros lib listing data ready aligned encoded addresses loaded id q.
  destruct lib as [size registry stores visible index code].
  destruct (E.prepare_next _ _ _ _ _ _ _ _ _ _ _ _ registry stores (proj1 encoded) addresses loaded)
    as (r & next & hit & same & imported & placed & paired & selected).
  rewrite <- size in placed,selected.
  pose proof (B.resolve_exact _ _ _ _ _ _ _ _ listing (proj2 registry) visible index ready
    stores data _ _ _ encoded) as decision.
  destruct (proj1 encoded) as [_ (ts & fs & gs & fts & defs & ins & es & ds & outs &
    shape & _ & _ & _ & check & _ & _ & _ & _ & _ & typed)].
  pose proof (proj2 (checked_types _ _ _ _ _ _ _ _ _ _ typed loaded)) as compatible.
  unfold B.result in decision. rewrite shape in decision.
  cbn [ModuleValidation.build mod_types mod_imports] in decision.
  rewrite check,addresses,compatible in decision.
  destruct decision as (other & b & bound & done & _ & _ & binding).
  rewrite hit in bound. injection bound as <-.
  assert (names : targets q id (L.functions r) (ModuleValidation.elements (L.sections d))).
  { subst d. exact (element_targets _ _ _ _ _ _ _ _ _ _ _ id visible index (proj1 encoded) hit imported loaded). }
  exists r,next,b. do 9 (split; [assumption|]). intros cost.
  assert (more : extends p q) by apply retained.
  destruct (Nat.ltb _ _) eqn:enough; [apply limited; now apply Nat.ltb_lt|].
  apply Nat.ltb_ge in enough. subst d.
  destruct (project _ _ _ _ _ _ _ _ _ _ stores aligned more binding names placed)
    as (out & t & allocated & aligned').
  destruct (install _ _ _ _ _ _ _ _ done allocated enough) as (installed & charge & view & channel).
  exists out,t. split; [assumption|]. split; [exact installed|].
  split; [exact charge|]. split; [exact view|]. split; [exact channel|exact aligned'].
Qed.
Print Assumptions from_bytes.
