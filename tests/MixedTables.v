(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia NArith.
From Wasm Require Import datatypes operations instantiation_spec interpreter_func.
From Proof Require Import IndexDecoding FunctionBridge BodyStream ContextDecoding HostExecution
  MeteredCalls EntryExecution CallExecution.
From Proof Require LinkedExecution RuntimeImports Initialization StateAccess ModuleExecution.
Import ListNotations interpreter_func.EmptyHost.
Module I := Initialization.
Module R := RuntimeImports.
Module A := ImportResolution.ResourceAddresses.
Module F := ImportResolution.FunctionAddresses.
Module V := ModuleValidation.
Module P := SectionPayloads.
Module L := LinkedExecution.
Module W := StoreViews.
Local Notation tags := TypingBridge.Indexed.tags_of.
Local Opaque Nat.pow Nat.div Nat.modulo.

(* The table identity is the allocating module's index. An alias always
   retains its owner's size and maximum. Every populated slot has a
   function signature, even when it points at a host or a re-export. *)
Definition owns all ref :=
  match ref with
  | None => True
  | Some t => exists m, nth_error all (fst (fst t)) = Some m /\ table (refs m) = Some t
  end.
Definition known all addr := exists tf, signature all addr = Some (tags tf).
Record valid all rows : Prop := {
  owners : forall m, In m all -> owns all (table (refs m));
  populated : forall id k addr, W.table_lookup rows id k None = Some addr ->
    exists m size cap, nth_error all id = Some m /\ table (refs m) = Some (id,size,cap) /\
      k < size /\ known all addr
}.

Lemma empty : valid [] [].
Proof. constructor; [contradiction|discriminate]. Qed.

Lemma prior {X} (all : list X) i x y :
  nth_error all i = Some x -> nth_error (all ++ [y]) i = Some x.
Proof. intros hit. rewrite nth_error_app1; [assumption|apply nth_error_Some; congruence]. Qed.

Lemma retained all m addr : known all addr -> known (all ++ [m]) addr.
Proof.
  unfold known,signature. intros [tf hit]. exists tf.
  destruct (nth_error all (fst addr)) as [owner|] eqn:here; [|discriminate].
  now rewrite (prior _ _ _ m here).
Qed.

Lemma extend all rows m :
  valid all rows -> owns (all ++ [m]) (table (refs m)) -> valid (all ++ [m]) rows.
Proof.
  intros [registered used] new. constructor.
  - intros obj member. apply in_app_iff in member as [old|[<-|[]]]; [|assumption].
    specialize (registered obj old). unfold owns in *.
    destruct (table (refs obj)) as [t|]; [|exact I].
    destruct registered as (owner & here & decl). exists owner. split; [now apply prior|assumption].
  - intros id k addr hit. destruct (used _ _ _ hit) as (owner & size & cap & here & decl & room & good).
    exists owner,size,cap. split; [now apply prior|]. split; [assumption|]. split; [assumption|now apply retained].
Qed.

Lemma count ts items ins :
  Forall2 (fun imp ty => module_import_typing (Build_t_context ts [] [] [] [] [] [] None)
    (imp_desc imp) ty = true) (map import_of items) ins ->
  V.count_at (V.counts items) 0 = length (ext_t_funcs ins).
Proof.
  revert ins. induction items as [|[[key name] [i|lo hi|lo hi|tag mut]] items ih];
    intros ins pairs; inversion pairs as [|imp ty imps tys ok more]; subst; [reflexivity|..].
  all: specialize (ih _ more); destruct ty; try discriminate; first [exact ih|exact (f_equal S ih)].
Qed.

Lemma indices check input source extra ts fts defs ins xs :
  P.encoding check input source extra ts fts defs ins xs ->
  I.valid_indices (length (ext_t_funcs ins) + length fts) (V.elements extra).
Proof.
  intros layout. pose proof (P.element_bytes _ _ _ _ _ _ _ _ _ layout) as segments.
  assert (V.total source 0 = length (ext_t_funcs ins) + length fts) as size.
  { unfold V.total. rewrite (count _ _ _ (P.imported_types _ _ _ _ _ _ _ _ _ layout)).
    f_equal. exact (V.paired_length _ _ _ (P.function_types _ _ _ _ _ _ _ _ _ layout)). }
  rewrite size in segments. clear -segments.
  destruct segments as [|bs rest parts _ sequence]; [constructor|].
  induction sequence as [|bytes part tail parts entry _ ih]; constructor; [|exact ih].
  destruct entry. cbn [snd]. match goal with
    | e : P.element_indices _ _ _ _ |- _ => now destruct e
  end.
Qed.

Lemma targets all m ts fts imports :
  Forall2 (fun addr tf => signature all addr = Some (tags tf)) (functions (refs m)) imports ->
  Forall2 (CodeSection.resolved ts) (funcs m) fts ->
  forall i, i < length imports + length fts ->
    known (all ++ [m]) (F.address (length all) (functions (refs m)) i).
Proof.
  intros imported declared i bound. unfold F.address,F.get_or.
  pose proof (V.paired_length _ _ _ imported) as size.
  destruct (lt_dec i (length imports)) as [early|local].
  - destruct (ModuleExecution.paired_right _ _ _ _ _ imported (nth_error_nth' _ (Tf [] []) early))
      as (ref & hit & sig).
    rewrite (nth_error_nth _ _ _ hit). apply retained. eexists. exact sig.
  - rewrite nth_overflow by lia. rewrite size.
    assert (i-length imports < length fts) as inside by lia.
    destruct (ModuleExecution.paired_right _ _ _ _ _ declared (nth_error_nth' _ (Tf [] []) inside))
      as ([id sig] & hit & _ & same).
    unfold known,signature. cbn [fst snd]. rewrite nth_error_app2,Nat.sub_diag by lia.
    cbn [nth_error]. rewrite hit. eexists. exact (f_equal (@Some _) same).
Qed.

Lemma from_import all rows ms ts b item out :
  valid all rows -> owns all (table b) ->
  R.bind_import all ms ts b item = Some out -> owns all (table out).
Proof.
  intros placed before. destruct item as [[key name] desc]. unfold R.bind_import.
  cbn [fst snd]. destruct (Requests.provider _ _ _) as [i|]; [|discriminate].
  rewrite lookup. destruct (nth_error all i) as [m|] eqn:here; [|discriminate].
  pose proof (owners _ _ placed _ (nth_error_In _ _ here)) as imported.
  destruct desc; unfold cond;
    repeat match goal with
    | |- context [match ?r with Some _ => _ | None => _ end] => destruct r; [|discriminate]
    | |- context [if ?c then _ else _] => destruct c; [|discriminate]
    end; intros [= <-]; assumption.
Qed.

Lemma from_imports all rows ms ts b items out :
  valid all rows -> owns all (table b) ->
  R.resolve_imports all ms ts b items = Some out -> owns all (table out).
Proof.
  intros good. revert b. induction items as [|item items ih]; intros b first; [now intros [= <-]|].
  cbn [R.resolve_imports]. destruct (R.bind_import _ _ _ _ _) as [next|] eqn:added; [|discriminate].
  exact (ih next (from_import _ _ _ _ _ _ _ good first added)).
Qed.

Lemma register all rows m old d :
  valid all rows -> owns all old -> table (refs m) = A.table (length all) old d ->
  valid (all ++ [m]) rows.
Proof.
  intros valid previous new. apply extend; [assumption|].
  destruct d as [[|size cap| |]|]; rewrite new; cbn [A.table].
  2: { exists m. split; [cbn [fst]; now rewrite nth_error_app2,Nat.sub_diag by lia|exact new]. }
  all: unfold owns in *; destruct old; [|exact I];
    destruct previous as (owner & here & decl); exists owner; split; [now apply prior|exact decl].
Qed.

Lemma written all rows m gs old parts writes n id0 :
  valid all rows -> In m all ->
  I.valid_indices n parts ->
  (forall i, i < n -> known all (F.address id0 (functions (refs m)) i)) ->
  I.entries id0 (functions (refs m)) gs old (table (refs m)) parts = Some writes ->
  valid all (rows ++ writes).
Proof.
  intros good member bounds typed.
  pose proof (owners _ _ good _ member) as owner.
  unfold I.entries. destruct (table (refs m)) as [[[id size] cap]|].
  2: { destruct parts; [intros [= <-]; now rewrite app_nil_r|discriminate]. }
  destruct owner as (provider & at_id & decl). cbn [fst] in at_id.
  destruct (SegmentPlacement.place _ _ _ _ _ _) as [items|] eqn:placed; [|discriminate].
  intros [= <-]. constructor; [exact (owners _ _ good)|].
  intros other k addr hit. destruct (Nat.eq_dec other id) as [->|different].
  - assert (I.slot_ok (known all) size k (W.table_lookup rows id k None)) as prev.
    { destruct (W.table_lookup rows id k None) as [prior|] eqn:before; [|exact I].
      destruct (populated _ _ good _ _ _ before) as (p & len & max & found & info & inside & target).
      rewrite at_id in found. injection found as <-. rewrite decl in info. injection info as <- <-.
      now split. }
    rewrite W.lookup_app in hit.
    pose proof (I.valid_lookup _ _ _ _ id _ _ _ _ _ k placed bounds typed _ prev) as now_valid.
    rewrite hit in now_valid. exists provider,size,cap. exact (conj at_id (conj decl now_valid)).
  - rewrite W.other_table in hit by assumption. exact (populated _ _ good _ _ _ hit).
Qed.

Theorem initialized all s name source extra b out t input ts fts defs ins xs :
  valid all (entries s) ->
  P.encoding UnicodeNames.utf8 input source extra ts fts defs ins xs ->
  R.imports all s (LinkedStores.Declaration name source extra) = Some b ->
  Forall2 (fun addr tf => signature all addr = Some (tags tf)) (functions b) (ext_t_funcs ins) ->
  I.initialize (length all) b s source extra = Some (out,t) ->
  functions out = functions b /\ valid (all ++ [guest name source extra out]) (entries t).
Proof.
  intros good layout bound imports.
  pose proof (from_imports _ _ _ _ I.fresh _ _ good I bound) as tab.
  unfold I.initialize.
  destruct (A.globals _ _ _ _ _) as [[vars values]|]; [|discriminate].
  destruct (I.entries _ _ _ _ _ _) as [writes|] eqn:placed; [|discriminate].
  destruct (A.memory _ _ _ _ _ _ _ _) as [[ref ms]|]; [|discriminate].
  intros [= <- <-]. split; [reflexivity|].
  match goal with |- valid (_ ++ [?m]) _ => set (obj := m) end.
  exact (written _ _ obj _ _ _ _ _ _ (register _ _ obj _ (ModuleContext.table source) good tab eq_refl)
    (ltac:(apply in_or_app; now right; left)) (indices _ _ _ _ _ _ _ _ _ layout)
    (targets all obj _ _ _ imports (P.function_types _ _ _ _ _ _ _ _ _ layout)) placed).
Qed.

(* One base per instance. Host bases refer to the suffix of the combined
   store, while a guest base indexes its own contiguous closure slice. *)
Definition projects bases (p : program) :=
  forall addr a tf, p addr a tf -> F.project bases addr = Some a.
Definition indexed all p :=
  exists bases, length bases = length (all : list instance) /\ projects bases p.

Lemma more all p (q : program) m base :
  indexed all p ->
  (forall addr a tf, q addr a tf ->
    p addr a tf \/ (fst addr = length all /\ a = base + snd addr)) ->
  indexed (all ++ [m]) q.
Proof.
  intros (bases & size & project) added. exists (bases ++ [base]).
  split; [now rewrite !app_length,size|].
  intros addr a tf hit. destruct (added _ _ _ hit) as [old|[same ->]].
  - apply F.retained. now apply (project _ _ tf).
  - unfold F.project. now rewrite same,nth_error_app2,size,Nat.sub_diag by lia.
Qed.

Definition sizes all id :=
  match nth_error all id with
  | None => (0,None)
  | Some m =>
    match table (refs m) with
    | None => (0,None)
    | Some (owner,size,cap) => if owner =? id then (size,option_map N.of_nat cap) else (0,None)
    end
  end.

Section Snapshot.
Variables (all : list instance) (rows : list W.entry_type) (bases : list nat).

Definition contents id :=
  map (fun k => option_bind (F.project bases) (W.table_lookup rows id k None))
    (List.seq 0 (fst (sizes all id))).

Definition array id := Build_tableinst (contents id) (snd (sizes all id)).
Definition history id := (id,fst (sizes all id),rows).
Definition tables := map array (List.seq 0 (length all)).
Definition histories := map history (List.seq 0 (length all)).

Lemma sequence {X} (f : nat -> X) n i :
  i < n -> nth_error (map f (List.seq 0 n)) i = Some (f i).
Proof.
  intros inside. rewrite nth_error_map. rewrite (nth_error_nth' _ 0 ltac:(rewrite seq_length; exact inside)).
  now rewrite seq_nth by assumption.
Qed.

Lemma length_contents id : length (contents id) = fst (sizes all id).
Proof. unfold contents. now rewrite map_length,seq_length. Qed.

Lemma cell id k : k < fst (sizes all id) ->
  nth k (contents id) None = option_bind (F.project bases) (W.table_lookup rows id k None).
Proof.
  intros inside. unfold contents. apply nth_error_nth.
  exact (sequence (fun j => option_bind (F.project bases) (W.table_lookup rows id j None)) _ _ inside).
Qed.

Variable p : program.
Hypotheses (good : valid all rows) (project : projects bases p)
  (complete : forall addr tf, signature all addr = Some (tags tf) -> exists a, p addr a tf).

Lemma filled id k addr :
  W.table_lookup rows id k None = Some addr ->
  k < fst (sizes all id) /\ exists a tf, F.project bases addr = Some a /\ p addr a tf.
Proof.
  intros found.
  destruct (populated _ _ good _ _ _ found) as (m & size & cap & here & decl & inside & tf & sig).
  split.
  - unfold sizes. now rewrite here,decl,Nat.eqb_refl.
  - destruct (complete _ _ sig) as [a entry]. exists a,tf. split; [now apply (project _ _ tf)|assumption].
Qed.

Lemma paired_tables :
  Forall2 (LinkedStores.table_agrees bases) histories (map table_data tables).
Proof.
  unfold histories,tables. rewrite map_map.
  induction (List.seq 0 (length all)) as [|id ids ih]; constructor; [|exact ih].
  split; [symmetry; exact (length_contents id)|].
  change (W.same_table bases id rows (contents id)). intros k inside.
  rewrite length_contents in inside. rewrite cell by assumption.
  destruct (W.table_lookup rows id k None) as [addr|] eqn:hit; [|exact I].
  destruct (proj2 (filled _ _ _ hit)) as (a & tf & projected & _).
  cbn [option_bind]. now rewrite projected.
Qed.

Lemma lookup_table m (owner : datatypes.instance) s (w : store_record) :
  In m all -> entries s = rows -> s_tables w = tables ->
  inst_tab owner = match table (refs m) with Some t => [fst (fst t)] | None => [] end ->
  forall c, let k := Wasm_int.nat_of_uint i32m c in
    let element := CallDispatch.element (MemoryExecution.layout w) (Build_frame [] owner) c in
    match table_entry s m k with
    | None => element = None
    | Some addr => exists a tf, element = Some a /\ p addr a tf
    end.
Proof.
  intros member same contents_ok owner_ok c k. cbn zeta.
  unfold table_entry,CallDispatch.element. cbn [f_inst]. rewrite owner_ok,same.
  pose proof (owners _ _ good m member) as source.
  destruct (table (refs m)) as [[[id size] cap]|]; [|reflexivity].
  destruct source as (provider & here & decl). cbn [fst] in here |- *.
  assert (id < length all) as inside by (apply nth_error_Some; congruence).
  unfold MemoryExecution.slots_of. cbn [MemoryExecution.layout MemoryExecution.tables_of].
  rewrite contents_ok. unfold tables. rewrite map_map.
  rewrite (nth_error_nth _ _ [] (sequence (fun i => table_data (array i)) _ _ inside)).
  change (table_data (array id)) with (contents id). fold k.
  destruct (W.table_lookup rows id k None) as [addr|] eqn:hit.
  - destruct (filled _ _ _ hit) as (bound & a & tf & target & entry).
    exists a,tf. split; [|exact entry]. rewrite cell,hit by assumption. exact target.
  - destruct (lt_dec k (fst (sizes all id))) as [bound|outside].
    + now rewrite cell,hit by assumption.
    + now rewrite nth_overflow by (rewrite length_contents; lia).
Qed.
End Snapshot.
