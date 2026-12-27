(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Strings.Byte Arith Lia ZArith.
From Proof Require IntegerFields UnicodeNames.
From Wasm Require Import datatypes operations instantiation_spec instantiation_func.
From Proof Require Import IndexDecoding FunctionBridge BodyStream CodeSection FunctionSections
  ModuleFraming ContextDecoding ModuleContext ModuleValidation ModuleCompleteness.
Import ListNotations.
Local Open Scope bool_scope.

(* Each entry describes its own bytes and leaves an arbitrary suffix.
   A section is absent or contains a count and exactly that many entries. *)
Definition stream := list Byte.byte.
Definition entry_type A := stream -> A -> stream -> Prop.
Definition accepts {A} (p : list nat -> option (A * list nat)) (format : entry_type A) :=
  forall input x rest, format input x rest -> p (bytes input) = Some (x,bytes rest).

Inductive sequence {A} (entry : entry_type A) : stream -> list A -> Prop :=
| empty : sequence entry [] []
| more input x tail xs :
    entry input x tail -> sequence entry tail xs -> sequence entry input (x :: xs).

Lemma vector_accepts {A} (p : list nat -> option (A * list nat)) entry input xs :
  accepts p entry -> counted (sequence entry) input xs ->
  Functions.vector p (option_map bytes input) = Some xs.
Proof.
  intros check layout. destruct layout as [|input rest xs size layout]; [reflexivity|].
  cbn [Functions.vector option_map]. unfold field_at in size. rewrite size.
  clear size. induction layout; [reflexivity|].
  cbn [length Functions.items]. now rewrite (check _ _ _ H), IHlayout.
Qed.

Definition text check (input : stream) (value : list nat) tail :=
  exists raw, CodeSection.framed input raw tail /\ value = bytes raw /\ check value = true.

Theorem name_grammar input value tail :
  text UnicodeNames.utf8 input value tail <->
  exists size raw cs, input = size ++ raw ++ tail /\
    IntegerFields.leb128 false 32 size (Z.of_nat (length raw)) /\
    value = bytes raw /\ UnicodeNames.spelling cs value.
Proof.
  unfold text, CodeSection.framed. split.
  - intros (raw & prefix & -> & valid). apply IntegerFields.exact_index in prefix.
    destruct prefix as (size & eq & encoded). apply UnicodeNames.utf8_exact in valid as [cs words].
    now exists size,raw,cs.
  - intros (size & raw & cs & eq & encoded & -> & words). exists raw.
    split; [apply IntegerFields.exact_index; now exists size|].
    split; [reflexivity|apply UnicodeNames.utf8_exact; now exists cs].
Qed.

Lemma name_accepts check : accepts (name check) (text check).
Proof.
  intros input value tail (raw & prefix & -> & valid).
  unfold name. rewrite (vector_complete _ _ _ prefix). now rewrite valid.
Qed.

Inductive limits : stream -> nat -> option nat -> stream -> Prop :=
| lower input lo tail : field_at input lo tail -> limits (x00 :: input) lo None tail
| capped input lo mid hi tail :
    field_at input lo mid -> field_at mid hi tail -> lo <= hi ->
    limits (x01 :: input) lo (Some hi) tail.

Lemma read_limits (is_table : bool) input lo hi tail :
  limits input lo hi tail ->
  bounds is_table (bytes input) =
    Some ((if is_table then Table lo hi else Memory lo hi),bytes tail).
Proof.
  intros size. destruct size; unfold field_at in *; cbn [bytes map bounds];
    rewrite H; [reflexivity|rewrite H0; reflexivity].
Qed.

Lemma ordered_limits input lo hi tail :
  limits input lo hi tail -> match hi with None => True | Some cap => lo <= cap end.
Proof. intros size. now destruct size. Qed.

Inductive global_type_bytes : stream -> nat -> bool -> stream -> Prop :=
| global_type_entry t (mut : bool) tail :
    In t [x7f;x7e;x7d;x7c] ->
    global_type_bytes (t :: (if mut then x01 else x00) :: tail) (Byte.to_nat t) mut tail.

Lemma read_global_type input tag mut tail :
  global_type_bytes input tag mut tail ->
  descriptor (3 :: bytes input) = Some (Global tag mut,bytes tail).
Proof.
  intros entry. destruct entry as [t [] tail choices];
    destruct choices as [<-|[<-|[<-|[<-|[]]]]]; reflexivity.
Qed.

Inductive descriptor_bytes (n : nat) : entry_type desc :=
| function_desc bs i tail :
    field_at bs i tail -> i < n -> descriptor_bytes n (x00 :: bs) (Func i) tail
| table_desc bs lo hi tail :
    limits bs lo hi tail -> descriptor_bytes n (x01 :: x70 :: bs) (Table lo hi) tail
| memory_desc bs lo hi tail :
    limits bs lo hi tail -> lo <= 65536 -> (forall cap, hi = Some cap -> cap <= 65536) ->
    descriptor_bytes n (x02 :: bs) (Memory lo hi) tail
| global_desc bs t mut tail :
    global_type_bytes bs t mut tail -> descriptor_bytes n (x03 :: bs) (Global t mut) tail.

Lemma descriptor_accepts n bs d tail :
  descriptor_bytes n bs d tail ->
  descriptor (bytes bs) = Some (d,bytes tail) /\ ContextDecoding.valid n d = true.
Proof.
  intros entry. destruct entry.
  - split; [cbn [bytes map descriptor]; unfold field_at in H; now rewrite H|now apply Nat.ltb_lt].
  - split; [exact (read_limits true _ _ _ _ H)|].
    pose proof (ordered_limits _ _ _ _ H) as ok. destruct hi; [|reflexivity].
    cbn [ContextDecoding.valid]. apply Bool.negb_true_iff, Nat.ltb_ge. exact ok.
  - split; [exact (read_limits false _ _ _ _ H)|].
    pose proof (ordered_limits _ _ _ _ H) as ok. destruct hi; cbn [ContextDecoding.valid];
      apply Bool.andb_true_iff; split; apply Nat.leb_le; eauto.
  - split; [exact (read_global_type _ _ _ _ H)|reflexivity].
Qed.

Inductive external_bytes check n : entry_type item_type :=
| import_entry bs source mid key rest d tail :
    text check bs source mid -> text check mid key rest -> descriptor_bytes n rest d tail ->
    external_bytes check n bs (source,key,d) tail.

Lemma import_accepts check n : accepts (external check n) (external_bytes check n).
Proof.
  intros bs x tail entry. destruct entry.
  destruct (descriptor_accepts _ _ _ _ H1) as [desc valid].
  unfold external. rewrite (name_accepts _ _ _ _ H), (name_accepts _ _ _ _ H0), desc.
  now rewrite valid.
Qed.

Inductive local_resource : kind -> entry_type desc :=
| local_tab bs lo hi tail : limits bs lo hi tail ->
    local_resource Tables (x70 :: bs) (Table lo hi) tail
| local_mem bs lo hi tail : limits bs lo hi tail -> lo <= 65536 ->
    (forall cap, hi = Some cap -> cap <= 65536) ->
    local_resource Memories bs (Memory lo hi) tail.

Lemma resource_accepts k : accepts (ContextDecoding.resource k) (local_resource k).
Proof.
  intros bs d tail entry. destruct entry; [exact (read_limits true _ _ _ _ H)|
    exact (read_limits false _ _ _ _ H)].
Qed.

Definition resources k xs input (d : option desc) :=
  let locals := match d with Some x => [x] | None => [] end in
  counted (sequence (local_resource k)) input locals /\
  ContextDecoding.count k xs + length locals <= 1.

Lemma local_valid k bs d tail :
  local_resource k bs d tail -> ContextDecoding.valid 0 d = true.
Proof.
  intros entry. destruct entry.
  - exact (proj2 (descriptor_accepts _ _ _ _ (table_desc 0 _ _ _ _ H))).
  - exact (proj2 (descriptor_accepts _ _ _ _ (memory_desc 0 _ _ _ _ H H0 H1))).
Qed.

Lemma definition_accepts k xs input d :
  resources k xs input d -> ContextDecoding.definition k (option_map bytes input) xs = Some d.
Proof.
  intros [layout limit]. unfold ContextDecoding.definition, cond, ltb.
  rewrite (vector_accepts _ _ _ _ (resource_accepts k) layout), (proj2 (Nat.ltb_ge _ _) limit).
  destruct d as [d|]; [|reflexivity].
  inversion layout; subst. match goal with
    | entry : sequence _ _ [_] |- _ => inversion entry; subst
  end.
  match goal with
    | entry : local_resource _ _ _ _ |- _ => now rewrite (local_valid _ _ _ _ entry)
  end.
Qed.

Inductive literal_bytes (types : list nat) : nat -> Byte.byte -> stream -> Prop :=
| get_import t raw i :
    field_at raw i [] -> nth_error types i = Some t -> 0 < t ->
    literal_bytes types t x23 raw
| const32 raw n : IntegerFields.leb128 true 32 raw n ->
    literal_bytes types 127 x41 raw
| const64 raw n : IntegerFields.leb128 true 64 raw n ->
    literal_bytes types 126 x42 raw
| single raw : length raw = 4 -> literal_bytes types 125 x43 raw
| double raw : length raw = 8 -> literal_bytes types 124 x44 raw.

Lemma literal_length types t op raw tail :
  literal_bytes types t op raw ->
  ModuleContext.width types t (Byte.to_nat op) (bytes (raw ++ tail)) = Some (length raw).
Proof.
  intros entry. destruct entry.
  - destruct (field_split _ _ _ tail H) as (n & len & value & rest & size).
    cbn [length] in size. rewrite Nat.add_0_r in size.
    change (match nth_error types (IndexDecoding.index (bytes (raw ++ tail))) with
      | None => None
      | Some u => cond (eqb t u && ltb 0 u) (IndexDecoding.width false 32 (bytes (raw ++ tail))) None
      end = Some (length raw)).
    unfold eqb, ltb. rewrite value, H0, Nat.eqb_refl, (proj2 (Nat.ltb_lt _ _) H1), len, size. reflexivity.
  1,2: apply IntegerFields.exact_integer in H as [len _]; unfold bytes; rewrite map_app;
    exact (proj1 (proj2 (prefix _ _ _ _ len) (bytes tail))).
  - rewrite H. reflexivity.
  - rewrite H. reflexivity.
Qed.

Lemma constant_accepts types t op raw tail :
  literal_bytes types t op raw ->
  constant types t (bytes (op :: raw ++ x0b :: tail)) =
    Some (Byte.to_nat op,bytes raw,bytes tail).
Proof.
  intros entry. cbn [constant bytes map]. rewrite (literal_length _ _ _ _ _ entry).
  unfold bytes, take, drop. rewrite map_app, nth_error_app2 by (rewrite map_length; lia).
  rewrite firstn_app, skipn_app, !map_length, Nat.sub_diag,
    firstn_map, firstn_all, app_nil_r.
  rewrite skipn_all2 by (rewrite map_length; lia).
  rewrite Nat.add_sub_swap by lia. now rewrite Nat.sub_diag.
Qed.

Inductive initializer_bytes types : entry_type global :=
| initialize bs t mut op raw tail :
    global_type_bytes bs t mut (op :: raw ++ x0b :: tail) ->
    literal_bytes types t op raw ->
    initializer_bytes types bs (t,mut,Byte.to_nat op,bytes raw) tail.

Lemma global_accepts types : accepts (init types) (initializer_bytes types).
Proof.
  intros bs x tail entry. destruct entry. unfold init.
  now rewrite (read_global_type _ _ _ _ H), (constant_accepts _ _ _ _ _ H0).
Qed.

Inductive export_bytes check (m : decoded) : entry_type export :=
| export_entry bs name mid kind i tail :
    text check bs name (kind :: mid) -> field_at mid i tail -> i < total m (Byte.to_nat kind) ->
    export_bytes check m bs (name,Byte.to_nat kind,i) tail.

Lemma export_accepts check m :
  accepts (exported check (counts (linked m)) (defined_counts m)) (export_bytes check m).
Proof.
  intros bs x tail entry. destruct entry as [bs name mid kind i tail text_bytes index bound].
  unfold exported. rewrite (name_accepts _ _ _ _ text_bytes). cbn [bytes map].
  unfold field_at in index. unfold total in bound. unfold ltb. now rewrite index, (proj2 (Nat.ltb_lt _ _) bound).
Qed.

Lemma fresh_name acc l : ~ In l (map label acc) -> available acc l = true.
Proof.
  induction acc as [|x acc ih]; [reflexivity|]. cbn [available map]. intros fresh.
  apply Bool.andb_true_iff. split; [|apply ih; intros hit; apply fresh; now right].
  apply Bool.negb_true_iff. destruct (equal _ _) eqn:same; [|reflexivity].
  apply equal_exact in same. exfalso. apply fresh. now left.
Qed.

Lemma names_accept acc xs : NoDup (map label (acc ++ xs)) -> names acc xs = Some (acc ++ xs).
Proof.
  revert acc. induction xs as [|x xs ih]; intros acc nd; [now rewrite app_nil_r|].
  assert (fresh : available acc (label x) = true).
  { apply fresh_name. rewrite map_app in nd. cbn [map] in nd.
    intros hit. apply (proj2 (NoDup_remove _ _ _ nd)). apply in_or_app. now left. }
  cbn [names]. unfold label in fresh. rewrite fresh. unfold cond.
  rewrite ih; now rewrite <- app_assoc.
Qed.

Lemma exports_accept check m input xs :
  counted (sequence (export_bytes check m)) input xs -> NoDup (map label xs) ->
  exports check (counts (linked m)) (defined_counts m) (option_map bytes input) = Some xs.
Proof.
  intros layout nd. unfold exports.
  rewrite (vector_accepts _ _ _ _ (export_accepts _ _) layout).
  exact (names_accept [] xs nd).
Qed.

Inductive start_bytes (funcs : list function_type) : option stream -> option nat -> Prop :=
| no_start : start_bytes funcs None None
| has_start bs i : field_at bs i [] -> nth_error funcs i = Some (Tf [] []) ->
    start_bytes funcs (Some bs) (Some i).

Lemma start_accepts m funcs input x :
  I.function_types (signatures m) (imported m) (declarations m) =
    map (fun tf => Some (I.tags_of tf)) funcs ->
  start_bytes funcs input x ->
  start (signatures m) (linked m) (declarations m) (option_map bytes input) = Some x.
Proof.
  intros types layout. destruct layout; [reflexivity|]. cbn [option_map start].
  unfold field_at in H. rewrite H. unfold ModuleValidation.index, I.index.
  unfold imported in types. now rewrite types, nth_error_map, H0.
Qed.

Lemma indices_accepted limit bs xs tail :
  IndexDecoding.fields bs xs tail -> Forall (fun i => i < limit) xs ->
  refs limit (length xs) (bytes bs) = Some (xs,bytes tail).
Proof.
  intros layout. induction layout; [reflexivity|].
  intros all. inversion all as [|? ? bound ok]; subst.
  cbn [length refs]. unfold field_at in H. unfold ltb. now rewrite H, (proj2 (Nat.ltb_lt _ _) bound),
    (IHlayout ok).
Qed.

Inductive element_indices limit : entry_type (list nat) :=
| element_vector bs mid xs tail :
    field_at bs (length xs) mid -> IndexDecoding.fields mid xs tail ->
    Forall (fun i => i < limit) xs -> element_indices limit bs xs tail.

Lemma elements_accept limit : accepts (functions_in limit) (element_indices limit).
Proof.
  intros bs xs tail entry. destruct entry. unfold functions_in, field_at in *.
  now rewrite H, (indices_accepted _ _ _ _ H0 H1).
Qed.

Definition data_bytes : entry_type (list nat) :=
  fun bs xs tail => exists raw, CodeSection.framed bs raw tail /\ xs = bytes raw.
Lemma data_accepts : accepts CodeSection.vector data_bytes.
Proof. intros bs xs tail (raw & prefix & ->). now apply vector_complete. Qed.

Inductive segment_bytes types (resource_count : nat) (payload : entry_type (list nat)) : entry_type chunk :=
| segment_entry bs op raw after xs tail :
    0 < resource_count ->
    field_at bs 0 (op :: raw ++ x0b :: after) -> literal_bytes types 127 op raw ->
    payload after xs tail -> segment_bytes types resource_count payload bs (0,Byte.to_nat op,bytes raw,xs) tail.

Lemma segments_accept types n p payload :
  accepts p payload -> accepts (segment p types (ltb 0 n)) (segment_bytes types n payload).
Proof.
  intros check bs chunk tail entry. destruct entry.
  unfold segment, ltb. unfold field_at in H0.
  rewrite H0, (proj2 (Nat.ltb_lt _ _) H), (constant_accepts _ _ _ _ _ H1), (check _ _ _ H2).
  reflexivity.
Qed.

(* In this layout every payload is specified by its fields and static
   side conditions. No premise asserts success of a section reader. *)
Record encoding check input m x tfs fts defs ins xs : Prop := {
  framed_module : format check true input xs;
  type_bytes : counted type_entries (lookup 1 xs) tfs;
  type_tags : signatures m = map I.tags_of tfs;
  import_bytes : counted (sequence (external_bytes check (length tfs))) (lookup 2 xs) (linked m);
  imported_types : Forall2 (fun imp t => module_import_typing
    (Build_t_context tfs [] [] [] [] [] [] None) (imp_desc imp) t = true) (imported m) ins;
  function_bytes : counted indices (lookup 3 xs) (map fst (declarations m));
  function_types : Forall2 (resolved tfs) (declarations m) fts;
  table_bytes : resources Tables (linked m) (lookup 4 xs) (table m);
  memory_bytes : resources Memories (linked m) (lookup 5 xs) (memory m);
  global_bytes : counted (sequence (initializer_bytes (map source_tag (ext_t_globs ins))))
    (lookup 6 xs) (variables m);
  export_entries : counted (sequence (export_bytes check m)) (lookup 7 xs) (labels x);
  export_names : NoDup (map label (labels x));
  startup_bytes : start_bytes (ext_t_funcs ins ++ fts) (lookup 8 xs) (startup x);
  element_bytes : counted (sequence (segment_bytes (map source_tag (ext_t_globs ins))
    (total m 1) (element_indices (total m 0)))) (lookup 9 xs) (elements x);
  code_bytes : section (declarations m) (lookup 10 xs) defs;
  rendered : bodies m = map flatten defs;
  data_entries : counted (sequence (segment_bytes (map source_tag (ext_t_globs ins))
    (total m 2) data_bytes)) (lookup 11 xs) (data x)
}.

Theorem section_acceptance check input m x tfs fts defs ins xs :
  encoding check input m x tfs fts defs ins xs -> assembled check input m x.
Proof.
  intros [framed types sigs imps typed funcs ftypes tabs mems globals exports fresh
    starts elems code raw data].
  exists xs,tfs,fts,defs. repeat (split; [assumption|]).
  apply imports_complete in typed. cbn [tc_types_t] in typed.
  pose proof (vector_accepts _ _ _ _ (import_accepts _ _) imps) as imports.
  pose proof (vector_valid _ _ _ _ (external_valid _ _) imports) as wf.
  destruct (import_types _ _ _ wf) as (externals & imported_types & _ & _ & sources_ok).
  unfold imported in typed. rewrite typed in imported_types. injection imported_types as <-.
  split.
  - unfold context_sections. rewrite sigs, map_length, sources_ok.
    split; [exact imports|]. split; [now apply definition_accepts|].
    split; [now apply definition_accepts|]. exact (vector_accepts _ _ _ _ (global_accepts _) globals).
  - unfold remaining_sections. cbn [selected ModuleFraming.exports ModuleFraming.start
      ModuleFraming.elements data_segments]. rewrite sources_ok.
    split; [now apply exports_accept|]. split.
    + assert (exists bs, entries (declarations m) bs defs) as [bs entries_ok].
      { destruct code; eauto. }
      destruct (entries_functions _ _ _ _ _ entries_ok ftypes) as (fs & _ & decl & gathered).
      eapply start_accepts; [|exact starts]. rewrite sigs, <- decl.
      exact (proj1 (proj2 (proj2 (I.import_lists _ _ [] _ _ _ gathered typed)))).
    + split.
      * exact (vector_accepts _ _ _ _ (segments_accept _ _ _ _ (elements_accept _)) elems).
      * exact (vector_accepts _ _ _ _ (segments_accept _ _ _ _ data_accepts) data).
Qed.

Lemma same_indices defs fs :
  Forall2 same_function defs fs ->
  map (fun f => let 'Mk_typeidx i := modfunc_type f in i) fs = map type_index defs.
Proof. intros pairs. induction pairs; [reflexivity|]. destruct H. cbn. now rewrite IHpairs. Qed.

Lemma same_types ts defs fs other :
  Forall2 same_function defs fs -> Forall2 same_function defs other ->
  gather_m_f_types ts fs = gather_m_f_types ts other.
Proof.
  intros first second.
  assert (indices : forall body, map (gather_m_f_type ts) body =
    map (fun i => if ssrnat.leq (S i) (length ts) then nth_error ts i else None)
      (map (fun f => let 'Mk_typeidx i := modfunc_type f in i) body)).
  { intros body. rewrite map_map. apply map_ext. intros [[i] locals code]. reflexivity. }
  unfold gather_m_f_types. now rewrite !indices, (same_indices _ _ first), (same_indices _ _ second).
Qed.

(* This direction starts with the bytes and an independently well-typed
   module. Its function bodies correspond to the encoded instruction
   trees. The reference type derivation
   supplies the typing premise. *)
Theorem accepted check input m x tfs fts defs ins xs fs gs es ds outs :
  encoding check input m x tfs fts defs ins xs ->
  Forall2 same_function defs fs ->
  module_typing (build m tfs fs gs es ds x) ins outs ->
  decode check (bytes input) = Some (m,x) /\
  seq.all (validate tfs fs gs (imported m) (tabs m) (mems m) fts) defs = true.
Proof.
  intros layout paired typed. split.
  - apply assembly_complete. exact (section_acceptance _ _ _ _ _ _ _ _ _ layout).
  - pose proof (code_bytes _ _ _ _ _ _ _ _ _ layout) as bodies.
    assert (exists bs, entries (declarations m) bs defs) as [bs entries_ok].
    { destruct bodies; eauto. }
    destruct (entries_functions _ _ _ _ _ entries_ok (function_types _ _ _ _ _ _ _ _ _ layout))
      as (other & related & decl & types).
    rewrite <- (same_types _ _ _ _ paired related) in types.
    pose proof (imports_complete _ _ _ (imported_types _ _ _ _ _ _ _ _ _ layout)) as imports.
    cbn [tc_types_t] in imports.
    pose proof (type_bytes _ _ _ _ _ _ _ _ _ layout) as definitions.
    rewrite (functions_agree _ _ _ _ _ _ _ _ types imports
      (signatures_core _ _ definitions) _ paired).
    apply checker_complete in typed. unfold build, module_type_checker in typed.
    rewrite types, imports in typed. cbn beta iota zeta in typed.
    destruct (seq.all (module_func_type_checker (context tfs gs (tabs m) (mems m) fts ins)) fs)
      eqn:ok; [reflexivity|].
    match type of typed with
    | context[seq.all (module_func_type_checker ?c) _] =>
        change c with (context tfs gs (tabs m) (mems m) fts ins) in typed
    end. rewrite ok in typed. discriminate.
Qed.

Print Assumptions name_grammar.
Print Assumptions section_acceptance.
Print Assumptions accepted.
