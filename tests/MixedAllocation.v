(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia.
From Proof Require Import IndexDecoding FunctionBridge BodyStream ContextDecoding
  HostExecution MeteredCalls.
From Proof Require MixedImports IntegerBridge Initialization ModuleContext ModuleValidation OffsetEvaluation
  SegmentPlacement StoreViews StoreEffects CapabilitySafety LinkedStores RuntimeImports.
Import ListNotations.
Module A := ImportResolution.ResourceAddresses.
Module I := Initialization.
Module V := ModuleValidation.
Module W := StoreViews.
Module C := CapabilitySafety.
Module L := LinkedStores.
Module R := RuntimeImports.
Local Opaque Nat.pow Nat.div Nat.modulo.

(* An initializer is a literal or a read through an imported global
   address. Integer constants use the same equations as guest code. *)
Definition bits op raw :=
  if Nat.eqb op 65 then IntegerBridge.constant_bits raw mod 2^32
  else if Nat.eqb op 66 then IntegerBridge.constant_bits raw
  else little raw.

Definition initial (refs : list A.global_ref) (old : list nat) op raw x :=
  if Nat.eqb op 35 then
    exists i rest addr, IndexDecoding.read raw = Some (i,rest) /\
      nth_error refs i = Some addr /\ nth_error old (A.slot addr) = Some x
  else x = bits op raw mod 2^64.

Lemma literal op raw : bits op raw = OffsetEvaluation.literal op raw.
Proof.
  unfold bits. destruct (Nat.eqb op 65) eqn:i32.
  - apply Nat.eqb_eq in i32. subst. apply IntegerBridge.literal32.
  - destruct (Nat.eqb op 66) eqn:i64.
    + apply Nat.eqb_eq in i64. subst. apply IntegerBridge.literal64.
    + unfold OffsetEvaluation.literal,eqb. now rewrite i32,i64.
Qed.

Lemma expression refs old op raw x :
  OffsetEvaluation.value refs old op raw = Some x <-> initial refs old op raw x.
Proof.
  unfold OffsetEvaluation.value,initial,cond,eqb.
  destruct (Nat.eqb op 35).
  - destruct (IndexDecoding.read raw) as [[i rest]|] eqn:read.
    + destruct (nth_error refs i) as [addr|] eqn:hit.
      * split; [intros given; now exists i,rest,addr|].
        intros (j & tail & a & eq & found & value). injection eq as <- <-.
        pose proof (eq_trans (eq_sym hit) found) as same. injection same as <-. exact value.
      * split; [discriminate|]. intros (j & tail & a & eq & found & _). injection eq as <- <-.
        discriminate (eq_trans (eq_sym hit) found).
    + split; [discriminate|]. intros (j & tail & a & eq & _). discriminate.
  - rewrite literal. split; congruence.
Qed.

(* Even while the implementation appends fresh addresses to its index
   space, it can read only the pre-allocation vector of global values. *)
Lemma fresh refs old op raw x i ty mut :
  length old <= i ->
  (initial (refs ++ [(i,ty,mut)]) old op raw x <-> initial refs old op raw x).
Proof.
  intro bound. unfold initial. destruct (Nat.eqb op 35); [|reflexivity]. split.
  - intros (j & tail & a & read & hit & value).
    destruct (lt_dec j (length refs)).
    + rewrite nth_error_app1 in hit by lia. now exists j,tail,a.
    + rewrite nth_error_app2 in hit by lia. destruct (j - length refs) as [|[|k]]; try discriminate.
      injection hit as <-. change (nth_error old i = Some x) in value.
      rewrite (proj2 (nth_error_None _ _) bound) in value. discriminate.
  - intros (j & tail & a & read & hit & value). exists j,tail,a. split; [assumption|].
    assert (j < length refs) by (apply nth_error_Some; intro bad; discriminate (eq_trans (eq_sym bad) hit)).
    rewrite nth_error_app1 by assumption. split; assumption.
Qed.

Definition init_global refs old (g : ModuleContext.global) :=
  initial refs old (snd (fst g)) (snd g).

Lemma fresh_values refs old i ty mut defs xs :
  length old <= i ->
  (Forall2 (init_global (refs ++ [(i,ty,mut)]) old) defs xs <->
   Forall2 (init_global refs old) defs xs).
Proof.
  intro bound. split; intro values; induction values; constructor; try assumption;
    unfold init_global in *; now apply (fresh refs old _ _ _ i ty mut bound).
Qed.

Definition addresses i (defs : list ModuleContext.global) :=
  map (fun '(addr,g) => (addr,fst (fst (fst g)),snd (fst (fst g))))
    (combine (seq i (length defs)) defs).

Lemma variables refs old i defs gs xs :
  length old <= i ->
  (A.globals OffsetEvaluation.value refs old i defs = Some (gs,xs) <->
    gs = addresses i defs /\ Forall2 (init_global refs old) defs xs).
Proof.
  revert i refs gs xs. induction defs as [|[[[ty mut] op] raw] defs ih]; intros i refs gs xs bound.
  - split; [intros [= <- <-]; split; [reflexivity|constructor]|].
    intros [-> values]. inversion values. reflexivity.
  - cbn [A.globals fst snd]. rewrite Nat.add_1_r.
    assert (slots : addresses i ((ty,mut,op,raw)::defs) = (i,ty,mut) :: addresses (S i) defs)
      by reflexivity.
    rewrite slots. split.
    + destruct (OffsetEvaluation.value _ _ _ _) as [x|] eqn:value; [|discriminate].
      destruct (A.globals _ _ _ _ _) as [[tail ys]|] eqn:rest; [|discriminate].
      intros [= <- <-]. apply ih in rest as [-> values]; [|lia].
      split; [reflexivity|]. constructor; [now apply expression|].
      exact (proj1 (fresh_values _ _ _ _ _ _ _ bound) values).
    + intros [-> values]. inversion values as [|g x ds ys init more]; subst.
      unfold init_global in init. cbn [fst snd] in init. apply expression in init. rewrite init.
      rewrite (proj2 (ih (S i) (refs ++ [(i,ty,mut)]) (addresses (S i) defs) ys ltac:(lia)));
        [reflexivity|]. split; [reflexivity|].
      exact (proj2 (fresh_values _ _ _ _ _ _ _ bound) more).
Qed.

(* Place every segment before committing any of them. The offset is
   an i32, but the end position is an unbounded sum. Empty segments
   may start exactly at the end of their destination. *)
Definition positioned refs old size (data : bool) (part : V.chunk) item :=
  let '(_,op,raw,payload) := part in
  exists x, initial refs old op raw x /\ item = (x mod 2^32,payload) /\
    x mod 2^32 + length payload <= size /\ (data = true -> length payload < 2^32).

Lemma positions refs old size data parts items :
  SegmentPlacement.place OffsetEvaluation.value refs old size data parts = Some items <->
    Forall2 (positioned refs old size data) parts items.
Proof.
  revert items. induction parts as [|[[[index op] raw] payload] parts ih]; intro items.
  - split; [intros [= <-]; constructor|]. intros rows. now inversion rows.
  - cbn [SegmentPlacement.place fst snd]. unfold cond,ltb,leb. split.
    + destruct (OffsetEvaluation.value _ _ _ _) as [x|] eqn:value; [|discriminate].
      destruct (orb _ _) eqn:test; [discriminate|].
      destruct (SegmentPlacement.place _ _ _ _ _ _) as [tail|] eqn:placed; [|discriminate].
      intros [= <-]. constructor; [|now apply ih].
      apply Bool.orb_false_iff in test as [end_ok len_ok]. apply Nat.ltb_ge in end_ok.
      exists x. split; [now apply expression|]. split; [reflexivity|]. split; [assumption|].
      intro yes. rewrite yes in len_ok. now apply Nat.leb_gt.
    + intros rows. inversion rows as [|part item ps tail fit more]; subst.
      destruct fit as (x & value & -> & end_ok & len_ok).
      apply expression in value. rewrite value,(proj2 (ih _) more).
      rewrite (proj2 (Nat.ltb_ge _ _) end_ok).
      destruct data; [rewrite (proj2 (Nat.leb_gt _ _) (len_ok eq_refl))|]; reflexivity.
Qed.

(* Resolve each element individually, preserving the table owner, the
   segment offset, and the order of the functions within each segment. *)
Definition row id fs owner (write : nat * list nat) (entry : W.entry_type) :=
  fst entry = (owner,fst write) /\
  Forall2 (MixedImports.address id fs) (snd write) (snd entry).

Lemma mapped {X Y} (f : X -> Y) (r : X -> Y -> Prop) :
  (forall x y, r x y <-> y = f x) ->
  forall xs ys, Forall2 r xs ys <-> ys = map f xs.
Proof.
  intros exact xs ys. split.
  - induction 1; [reflexivity|]. cbn [map]. f_equal; [now apply exact|assumption].
  - intros ->. induction xs; constructor; [now apply exact|assumption].
Qed.

Lemma rows_exact id fs owner writes rows :
  Forall2 (row id fs owner) writes rows <-> rows = map (W.segment id fs owner) writes.
Proof.
  apply mapped. intros [offset values] [[dest start] targets].
  assert (forall i a, MixedImports.address id fs i a <-> a = MixedImports.F.address id fs i) as at_i.
  { intros. rewrite MixedImports.address_exact,R.redirect. split; congruence. }
  unfold row,W.segment. cbn [fst snd]. rewrite (mapped _ _ at_i).
  split; [intros [[= -> ->] ->]|intros [= -> -> ->]]; auto.
Qed.

Definition table_rows id fs refs old (dest : option A.table_ref) parts rows :=
  match dest with
  | None => parts = [] /\ rows = []
  | Some (owner,size,_) =>
    exists writes, Forall2 (positioned refs old size false) parts writes /\
      Forall2 (row id fs owner) writes rows
  end.

Lemma elements id fs refs old dest parts rows :
  I.entries id fs refs old dest parts = Some rows <-> table_rows id fs refs old dest parts rows.
Proof.
  unfold I.entries,table_rows. destruct dest as [[[owner size] cap]|].
  - set (placed := SegmentPlacement.place _ _ _ _ _ _).
    assert (forall writes, Forall2 (positioned refs old size false) parts writes <->
      placed = Some writes) as agree by (intro; symmetry; apply positions).
    split.
    + destruct placed as [writes|]; [|discriminate]. intros [= <-]. exists writes. split; [now apply agree|now apply rows_exact].
    + intros (writes & inputs & resolved). apply rows_exact in resolved. now rewrite (proj1 (agree _) inputs),resolved.
  - destruct parts as [|part parts].
    + split; [intros [= <-]; auto|intros [_ ->]; reflexivity].
    + split; [discriminate|intros [bad _]; discriminate].
Qed.

(* Describe sparse writes by their size and every visible cell. A new
   page has 65536 bytes. Missing earlier slots remain empty pages. *)
Definition edit {T} (xs : list T) n d k x ys :=
  length ys = Nat.max n (length xs) /\
  forall i, nth i ys d = if Nat.eq_dec i k then x else nth i xs d.

Lemma edit_exact {T} (xs : list T) n d k x ys :
  k < n -> (edit xs n d k x ys <-> ys = W.set (W.pad xs n d) k x).
Proof.
  intros bound.
  assert (size : length (W.set (W.pad xs n d) k x) = Nat.max n (length xs)).
  { rewrite StoreEffects.set_length. unfold W.pad,cond,ltb,W.replicate.
    destruct (Nat.ltb (length xs) n) eqn:grow.
    - apply Nat.ltb_lt in grow. rewrite app_length,firstn_length,repeat_length. lia.
    - apply Nat.ltb_ge in grow. lia. }
  assert (at_i : forall i, nth i (W.set (W.pad xs n d) k x) d =
    if Nat.eq_dec i k then x else nth i xs d).
  { intros i. rewrite W.set_read by (pose proof (W.pad_length xs n d); lia).
    now rewrite W.pad_read. }
  split.
  - intros [len same]. apply nth_ext with (d:=d) (d':=d); [congruence|].
    intros i _. now rewrite at_i.
  - intros ->. now split.
Qed.

Definition cell pages addr b result :=
  let slot := addr / 65536 in
  exists page,
    edit (nth slot pages []) 65536 0 (addr mod 65536) b page /\
    edit pages (slot+1) [] slot page result.

Lemma cell_exact pages addr b result :
  cell pages addr b result <-> result = W.put pages addr b.
Proof.
  unfold cell,W.put,W.get_or. rewrite W.pad_read.
  split.
  - intros (page & inside & outside).
    apply edit_exact in inside; [|apply Nat.mod_upper_bound; discriminate].
    apply edit_exact in outside; [now rewrite inside in outside|lia].
  - intros ->. eexists. split.
    + apply edit_exact; [apply Nat.mod_upper_bound; discriminate|reflexivity].
    + apply edit_exact; [lia|reflexivity].
Qed.

Fixpoint copy pages start (xs : list nat) result {struct xs} : Prop :=
  match xs with
  | [] => result = pages
  | b :: rest =>
    (start < 2^32 /\ exists next, cell pages start b next /\ copy next (start+1) rest result) \/
    (2^32 <= start /\ result = pages)
  end.

Lemma copy_exact pages start xs result :
  copy pages start xs result <-> result = W.write_bytes pages start xs.
Proof.
  revert pages start. induction xs as [|b rest ih]; intros pages start; [reflexivity|].
  cbn [copy W.write_bytes]. unfold cond,ltb. destruct (Nat.ltb start (2^32)) eqn:ok.
  2: { apply Nat.ltb_ge in ok. split; [intros [[bad _]|[_ ->]]; [lia|reflexivity]|now right]. }
  apply Nat.ltb_lt in ok. split.
  - intros [[_ (next & put & more)]|[bad _]]; [|lia].
    apply cell_exact in put. subst next. now apply ih.
  - intros done. left. split; [exact ok|].
    exists (W.put pages start b). split; [now apply cell_exact|now apply ih].
Qed.

Fixpoint written pages (writes : list (nat * list nat)) result :=
  match writes with
  | [] => result = pages
  | (start,xs)::rest => exists next, copy pages start xs next /\ written next rest result
  end.

Lemma writes_ordered writes pages result :
  written pages writes result <-> result = W.commit pages writes.
Proof.
  revert pages. induction writes as [|[start xs] rest ih]; intros pages; [reflexivity|].
  cbn [written W.commit fst snd]. split.
  - intros (next & stored & more). apply copy_exact in stored. subst next. now apply ih.
  - intros done. eexists. split; [apply copy_exact; reflexivity|now apply ih].
Qed.

Definition bytes refs old parts (m : A.linear) after :=
  let '(size,cap,pages) := m in
  exists writes result, Forall2 (positioned refs old (size * 65536) true) parts writes /\
    written pages writes result /\ after = (size,cap,result).

Lemma data refs old parts m after :
  I.image m refs old parts = Some after <-> bytes refs old parts m after.
Proof.
  destruct m as [[size cap] pages]. unfold I.image,bytes. cbn [fst snd]. split.
  - destruct (SegmentPlacement.place _ _ _ _ _ _) as [writes|] eqn:placed; [|discriminate].
    intros [= <-]. exists writes,(W.commit pages writes).
    split; [now apply positions|]. split; [now apply writes_ordered|reflexivity].
  - intros (writes & result & inputs & stored & ->). apply positions in inputs.
    apply writes_ordered in stored. now rewrite inputs,stored.
Qed.

(* For an import, replace just the selected memory. A local definition
   instead appends a fresh, initially zero-filled memory to the store. *)
Definition storage refs old parts (ms : list A.linear) (imported : option A.memory_ref)
    (decl : option desc) selected result :=
  match imported,decl with
  | Some (i,cap),_ =>
    exists before m rest after,
      ms = before ++ m :: rest /\ length before = i /\ bytes refs old parts m after /\
      selected = Some (i,cap) /\ result = before ++ after :: rest
  | None,Some (Memory lo hi) =>
    exists after, bytes refs old parts (lo,I.ceiling hi,[]) after /\
      selected = Some (length ms,hi) /\ result = ms ++ [after]
  | None,_ => parts = [] /\ selected = None /\ result = ms
  end.

Lemma replace {T} (before rest : list T) m after :
  W.set (before ++ m :: rest) (length before) after = before ++ after :: rest.
Proof. induction before; [reflexivity|]. cbn [W.set app length]. now rewrite IHbefore. Qed.

Lemma memories_exact refs old parts ms imported decl selected result :
  A.memory I.image W.set imported decl ms refs old parts = Some (selected,result) <->
    storage refs old parts ms imported decl selected result.
Proof.
  unfold A.memory,storage. destruct imported as [[i cap]|].
  - cbn [fst]. split.
    + destruct (nth_error ms i) as [m|] eqn:hit; [|discriminate].
      destruct (I.image _ _ _ _) as [after|] eqn:placed; [|discriminate].
      intros [= <- <-]. apply nth_error_split in hit as (before & rest & -> & <-).
      exists before,m,rest,after. rewrite replace. apply data in placed. auto.
    + intros (before & m & rest & after & -> & <- & placed & -> & ->).
      apply data in placed. rewrite nth_error_app2,Nat.sub_diag by lia.
      cbn [nth_error]. now rewrite placed,replace.
  - destruct decl as [[i|lo hi|lo hi|tag mut]|].
    1,2,4,5: destruct parts; split; try discriminate;
      try (intros [= <- <-]; auto); try (intros [_ [-> ->]]; reflexivity); intros [bad _]; discriminate.
    change (match hi with Some n => n | None => 65536 end) with (I.ceiling hi).
    split.
    + destruct (I.image _ _ _ _) as [after|] eqn:placed; [|discriminate].
      intros [= <- <-]. exists after. apply data in placed. auto.
    + intros (after & placed & -> & ->). apply data in placed. now rewrite placed.
Qed.

Definition destination (id : nat) imported decl :=
  match decl with
  | Some (Table lo hi) => Some (id,lo,hi)
  | _ => imported
  end.

(* All expressions see the same pre-allocation globals. No new store
   exists unless every initialization and both segment lists succeed. *)
Definition allocation id b s source extra result :=
  let refs := global_refs b in
  let old := globals s in
  let defs := ModuleContext.variables source in
  let fresh := addresses (length old) defs in
  let tab := destination id (table b) (ModuleContext.table source) in
  exists values rows selected ms,
    Forall2 (init_global refs old) defs values /\
    table_rows id (functions b) refs old tab (V.elements extra) rows /\
    storage refs old (V.data extra) (memories s) (memory b) (ModuleContext.memory source) selected ms /\
    result = (bind (functions b) (refs ++ fresh) tab selected,
      shared ms (pages_left s) (old ++ values) (entries s ++ rows) (output s)).

Theorem exact id b s source extra result :
  I.initialize id b s source extra = Some result <-> allocation id b s source extra result.
Proof.
  unfold I.initialize,allocation. cbn zeta.
  set (refs := global_refs b). set (old := globals s).
  set (defs := ModuleContext.variables source).
  change (A.table id (table b) (ModuleContext.table source))
    with (destination id (table b) (ModuleContext.table source)).
  split.
  - destruct (A.globals _ _ _ _ _) as [[gs values]|] eqn:vars; [|discriminate].
    destruct (I.entries _ _ _ _ _ _) as [rows|] eqn:slots; [|discriminate].
    destruct (A.memory _ _ _ _ _ _ _ _) as [[selected ms]|] eqn:images; [|discriminate].
    intros [= <-]. apply variables in vars as [-> given]; [|lia].
    exists values,rows,selected,ms. split; [assumption|]. split; [now apply elements|].
    split; [now apply memories_exact|reflexivity].
  - intros (values & rows & selected & ms & given & slots & images & ->).
    apply elements in slots. apply memories_exact in images.
    pose proof (proj2 (variables refs old (length old) defs (addresses (length old) defs)
      values (le_n _)) (conj eq_refl given)) as vars.
    now rewrite vars,slots,images.
Qed.

Corollary rejected id b s source extra :
  I.initialize id b s source extra = None <->
    ~ exists result, allocation id b s source extra result.
Proof.
  split.
  - intros denied [result allowed]. apply exact in allowed. congruence.
  - intros denied. destruct (I.initialize _ _ _ _ _) as [result|] eqn:loaded; [|reflexivity].
    exfalso. apply denied. exists result. now apply exact.
Qed.

(* Frame the writes by the declared segment intervals, including for
   aliases of an imported memory or table in earlier instances. *)
Definition covers refs old (parts : list V.chunk) k :=
  exists index op raw payload x, In (index,op,raw,payload) parts /\
    initial refs old op raw x /\ x mod 2^32 <= k < x mod 2^32 + length payload.

Lemma outside refs old size data parts writes k :
  Forall2 (positioned refs old size data) parts writes ->
  ~ covers refs old parts k ->
  Forall (fun '(start,payload) => start + length payload <= size /\
    (k < start \/ start + length payload <= k)) writes.
Proof.
  induction 1 as [|[[[index op] raw] payload] item parts writes fit more ih]; intro missed; constructor.
  - destruct fit as (x & value & -> & end_ok & _). split; [assumption|].
    destruct (lt_dec k (x mod 2^32)); [now left|right].
    destruct (le_dec (x mod 2^32 + length payload) k); [assumption|].
    exfalso. apply missed. exists index,op,raw,payload,x. split; [now left|]. split; [assumption|lia].
  - apply ih. intros (j & code & bs & xs & x & member & hit).
    apply missed. exists j,code,bs,xs,x. split; [now right|assumption].
Qed.

Lemma untouched refs old parts m after :
  StoreEffects.valid m -> bytes refs old parts m after ->
  fst after = fst m /\ forall k, ~ covers refs old parts k ->
    W.read_byte (snd after) k = W.read_byte (snd m) k.
Proof.
  destruct m as [[size cap] pages]. intros [bound _] (writes & result & layout & stored & ->).
  change (size <= 65536) in bound. split; [reflexivity|]. intros k missed.
  pose proof (outside _ _ _ _ _ _ _ layout missed) as clean.
  assert (limit : size * 65536 <= 2^32).
  { rewrite Nat.mul_comm. now apply LinkedStores.size_bound. }
  apply writes_ordered in stored. subst result. cbn [snd]. clear -clean limit.
  revert pages. induction clean as [|[start xs] writes [end_ok gap] _ ih]; intro pages; [reflexivity|].
  cbn [W.commit fst snd]. rewrite ih,W.write_read by lia.
  destruct gap as [before|past].
  - now rewrite (proj2 (Nat.leb_gt start k) before).
  - rewrite (proj2 (Nat.ltb_ge (k-start) (length xs)) ltac:(lia)),Bool.andb_false_r. reflexivity.
Qed.

Lemma cells id fs refs old dest parts rows history i k :
  table_rows id fs refs old dest parts rows ->
  ((forall size cap, dest <> Some (i,size,cap)) \/ ~ covers refs old parts k) ->
  W.table_lookup (history ++ rows) i k None = W.table_lookup history i k None.
Proof.
  unfold table_rows. destruct dest as [[[owner size] cap]|].
  2: { intros [_ ->] _. now rewrite app_nil_r. }
  intros (writes & layout & resolved) gap. apply rows_exact in resolved. subst rows.
  destruct (Nat.eq_dec i owner) as [->|other]; [|now apply W.other_table].
  destruct gap as [other|missed]; [exfalso; now apply (other size cap)|].
  pose proof (outside _ _ _ _ _ _ _ layout missed) as clean.
  rewrite W.lookup_app. generalize (W.table_lookup history owner k None). clear -clean.
  induction clean as [|[start xs] writes [_ gap] _ ih]; intro prev; [reflexivity|].
  cbn [map W.segment W.table_lookup fst snd]. rewrite ih,map_length.
  unfold cond,leb,ltb. destruct gap as [before|past].
  - now rewrite (proj2 (Nat.leb_gt start k) before),!Bool.andb_false_r.
  - now rewrite (proj2 (Nat.ltb_ge (k-start) (length xs)) ltac:(lia)),Bool.andb_false_r.
Qed.

Definition retained refs old parts (imported : option A.memory_ref) (ms result : list A.linear) :=
  forall j m, nth_error ms j = Some m ->
    exists after, nth_error result j = Some after /\ fst after = fst m /\
      forall k, ((forall hi, imported <> Some (j,hi)) \/ ~ covers refs old parts k) ->
        W.read_byte (snd after) k = W.read_byte (snd m) k.

Lemma kept refs old parts imported ms decl selected result :
  Forall StoreEffects.valid ms ->
  storage refs old parts ms imported decl selected result ->
  retained refs old parts imported ms result.
Proof.
  unfold storage,retained. intros valid init j m found.
  destruct imported as [[i cap]|].
  - destruct init as (before & original & rest & after & -> & <- & placed & _ & ->).
    destruct (lt_dec j (length before)) as [earlier|later].
    + exists m. rewrite nth_error_app1 in found |- * by lia. auto.
    + rewrite nth_error_app2 in found |- * by lia.
      destruct (Nat.eq_dec j (length before)) as [->|diff].
      * rewrite Nat.sub_diag in found |- *. injection found as ->.
        apply Forall_app in valid as [_ tail]. inversion tail; subst.
        destruct (untouched _ _ _ _ _ ltac:(eassumption) placed) as [size same].
        exists after. split; [reflexivity|]. split; [assumption|].
        intros k [other|gap]; [exfalso; now apply (other cap)|now apply same].
      * destruct (j - length before) eqn:pos; [lia|]. exists m. auto.
  - exists m. destruct decl as [[i|lo hi|lo hi|tag mut]|];
      try solve [destruct init as [_ [_ ->]]; auto].
    destruct init as (after & _ & _ & ->). rewrite nth_error_app1 by (apply nth_error_Some; congruence). auto.
Qed.

(* State just before running the start function. An old memory keeps
   its size and limit. Every byte and table slot outside the addressed
   intervals is unchanged, as are all old globals and the host channel. *)
Definition framed id b s source extra t :=
  let refs := global_refs b in
  let old := globals s in
  let tab := destination id (table b) (ModuleContext.table source) in
  output t = output s /\
  (forall j, j < length old -> nth_error (globals t) j = nth_error old j) /\
  retained refs old (V.data extra) (memory b) (memories s) (memories t) /\
  forall i k, ((forall size cap, tab <> Some (i,size,cap)) \/ ~ covers refs old (V.elements extra) k) ->
    slot (rev (entries t)) i k = slot (rev (entries s)) i k.

Definition isolated plan quota limit :=
  forall all s budget, C.stage plan quota limit (all,s,budget) ->
    forall d next t, R.install all s d = Some (next,t) ->
    exists b, R.imports all s d = Some b /\
      framed (length all) b s (L.source d) (L.sections d) t.

Theorem staged plan quota limit : Forall C.suitable plan -> isolated plan quota limit.
Proof.
  intros good all s budget stage d next t.
  pose proof (C.images _ _ _ _ (proj1 (C.stages _ _ _ _ good stage))) as valid.
  unfold R.install. cbn zeta.
  destruct (R.imports _ _ _) as [b|] eqn:imports; [|discriminate].
  destruct (I.budget _ _) as [pages|]; [|discriminate].
  destruct (I.initialize _ _ _ _ _) as [[out u]|] eqn:init; [|discriminate].
  intros [= _ <-]. exists b. split; [reflexivity|].
  apply exact in init. destruct init as (values & rows & selected & ms & vars & slots & memory_ok & pair).
  injection pair as -> ->. unfold framed. cbn [entries memories globals output].
  split; [reflexivity|]. split; [intros; now apply nth_error_app1|]. split.
  - exact (kept _ _ _ _ _ _ _ _ valid memory_ok).
  - intros i k gap. rewrite !latest. exact (cells _ _ _ _ _ _ _ _ _ _ slots gap).
Qed.
