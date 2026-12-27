(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Strings.Byte Arith Lia.
From Wasm Require Import datatypes operations instantiation_spec instantiation_func.
From Proof Require Import IndexDecoding FunctionBridge BodyStream CodeSection FunctionSections
  ModuleFraming ContextDecoding ModuleContext ModuleValidation ModuleCompleteness SectionPayloads.
From Proof Require IntegerFields UnicodeNames.
Import ListNotations.
Local Open Scope bool_scope.

(* Recover the suffix as bytes at every step. Requiring the tail at zero
   entries to be empty rules out trailing input even in empty sections. *)
Definition recovers {A} (p : list nat -> option (A * list nat)) (format : entry_type A) :=
  forall input x rest, p (bytes input) = Some (x,rest) ->
    exists tail, rest = bytes tail /\ format input x tail.

Lemma vector_recovers {A} (p : list nat -> option (A * list nat)) entry input xs :
  recovers p entry -> Functions.vector p (option_map bytes input) = Some xs ->
  counted (sequence entry) input xs.
Proof.
  intros recover. destruct input as [input|]; [|intros [= <-]; constructor].
  cbn [option_map Functions.vector].
  destruct (read (bytes input)) as [[n rs]|] eqn:size; [|discriminate].
  destruct (read_suffix _ _ _ size) as [bs ->].
  assert (forall rest ys, Functions.items p n (bytes rest) = Some ys ->
    length ys = n /\ sequence entry rest ys) as parse.
  { clear size. induction n as [|n ih]; intros rest ys.
    - destruct rest; [|discriminate]. intros [= <-]. split; constructor.
    - cbn [Functions.items]. destruct (p (bytes rest)) as [[y tail]|] eqn:head; [|discriminate].
      destruct (recover _ _ _ head) as [after [-> first]].
      destruct (Functions.items p n (bytes after)) as [more|] eqn:hit; [|discriminate].
      intros [= <-]. destruct (ih _ _ hit) as [len entries].
      split; [now cbn [length]; rewrite len|econstructor; eauto]. }
  intros hit. destruct (parse _ _ hit) as [<- layout]. econstructor; eauto.
Qed.

Lemma text_recovers check : recovers (name check) (text check).
Proof.
  intros input x rest. unfold name, cond.
  destruct (CodeSection.vector _) as [[raw suffix]|] eqn:frame; [|discriminate].
  destruct (vector_sound _ _ _ frame) as (word & tail & framed & -> & ->).
  destruct (check (bytes word)) eqn:ok; [|discriminate].
  intros [= <- <-]. exists tail. split; [reflexivity|now exists word].
Qed.

Local Ltac identify b test :=
  apply Nat.eqb_eq in test; apply (f_equal Byte.of_nat) in test;
  rewrite Byte.of_to_nat in test; injection test as ->.

Lemma bounds_recovers (tab : bool) n input d rest :
  bounds tab (bytes input) = Some (d,rest) -> ContextDecoding.valid n d = true ->
  exists lo hi tail, d = (if tab then Table lo hi else Memory lo hi) /\
    rest = bytes tail /\ limits input lo hi tail /\
    (tab = false -> lo <= 65536 /\ (forall cap, hi = Some cap -> cap <= 65536)).
Proof.
  destruct input as [|flag bs]; [discriminate|].
  change (bytes (flag :: bs)) with (Byte.to_nat flag :: bytes bs).
  unfold bounds, cond.
  destruct (read (bytes bs)) as [[lo suffix]|] eqn:size; [|discriminate].
  destruct (read_suffix _ _ _ size) as [mid ->].
  destruct (eqb (Byte.to_nat flag) 0) eqn:zero.
  - identify flag zero. intros [= <- <-] valid. exists lo,None,mid.
    split; [reflexivity|]. split; [reflexivity|]. split; [now constructor|].
    intros ->. apply Bool.andb_true_iff in valid as [le _].
    split; [now apply Nat.leb_le|discriminate].
  - destruct (read (bytes mid)) as [[hi rs]|] eqn:cap; [|discriminate].
    destruct (eqb (Byte.to_nat flag) 1) eqn:one; [|discriminate].
    identify flag one. destruct (read_suffix _ _ _ cap) as [tail ->].
    intros [= <- <-] valid. exists lo,(Some hi),tail.
    split; [reflexivity|]. split; [reflexivity|].
    destruct tab.
    + split; [|discriminate]. econstructor; [exact size|exact cap|].
      now apply Bool.negb_true_iff, Nat.ltb_ge in valid.
    + apply Bool.andb_true_iff in valid as [le bound].
      apply Nat.leb_le in le,bound. split; [econstructor; eauto|].
      intros _. split; [lia|intros x [= <-]; assumption].
Qed.

Lemma type_tag t : tags [Byte.to_nat t] = true -> In t [x7f;x7e;x7d;x7c].
Proof.
  intros ok. pose proof (local_tag t) as ty. rewrite ok in ty.
  destruct (TypingBridge.TypeTags.parse t) as [v|]; [|discriminate].
  injection ty as eq. apply (f_equal Byte.of_nat) in eq. rewrite Byte.of_to_nat in eq.
  destruct v; injection eq as <-; cbn [In]; auto.
Qed.

Lemma global_recovers bs d rest :
  descriptor (3 :: bytes bs) = Some (d,rest) ->
  exists t w tail, d = Global t w /\ rest = bytes tail /\ global_type_bytes bs t w tail.
Proof.
  destruct bs as [|t [|flag tail]]; try discriminate.
  change (bytes (t :: flag :: tail)) with (Byte.to_nat t :: Byte.to_nat flag :: bytes tail).
  cbn [descriptor]. unfold cond.
  destruct (tags [Byte.to_nat t] && (eqb (Byte.to_nat flag) 0 || eqb (Byte.to_nat flag) 1))
    eqn:ok; [|discriminate].
  apply Bool.andb_true_iff in ok as [ty mut]. apply type_tag in ty.
  intros [= <- <-]. apply Bool.orb_true_iff in mut as [zero|one].
  - identify flag zero. exists (Byte.to_nat t),false,tail. split; [reflexivity|].
    split; [reflexivity|now apply (global_type_entry _ false)].
  - identify flag one. exists (Byte.to_nat t),true,tail. split; [reflexivity|].
    split; [reflexivity|now apply (global_type_entry _ true)].
Qed.

Lemma resource_recovers k n input d rest :
  ContextDecoding.resource k (bytes input) = Some (d,rest) -> ContextDecoding.valid n d = true ->
  exists tail, rest = bytes tail /\ local_resource k input d tail.
Proof.
  destruct k.
  - destruct input as [|elem bs]; [discriminate|].
    change (bytes (elem :: bs)) with (Byte.to_nat elem :: bytes bs).
    unfold ContextDecoding.resource, descriptor, cond. cbn [eqb Nat.eqb].
    destruct (eqb (Byte.to_nat elem) 112) eqn:tag; [|discriminate].
    identify elem tag. intros hit valid.
    destruct (bounds_recovers true _ _ _ _ hit valid) as (lo & hi & tail & -> & -> & size & _).
    exists tail. split; [reflexivity|now constructor].
  - intros hit valid.
    destruct (bounds_recovers false n input _ _ hit valid) as (lo & hi & tail & -> & -> & size & cap).
    destruct (cap eq_refl) as [min max]. exists tail. split; [reflexivity|now constructor].
Qed.

Lemma descriptor_recovers n input d rest :
  descriptor (bytes input) = Some (d,rest) -> ContextDecoding.valid n d = true ->
  exists tail, rest = bytes tail /\ descriptor_bytes n input d tail.
Proof.
  destruct input as [|tag bs]; [discriminate|].
  change (bytes (tag :: bs)) with (Byte.to_nat tag :: bytes bs).
  unfold descriptor, cond. destruct (eqb (Byte.to_nat tag) 0) eqn:func.
  - identify tag func. destruct (read (bytes bs)) as [[i suffix]|] eqn:idx; [|discriminate].
    destruct (read_suffix _ _ _ idx) as [tail ->]. intros [= <- <-] valid.
    exists tail. split; [reflexivity|]. constructor; [assumption|now apply Nat.ltb_lt].
  - destruct (eqb (Byte.to_nat tag) 1) eqn:tab.
    + identify tag tab. intros hit valid.
      destruct (resource_recovers Tables n bs _ _ hit valid) as (tail & -> & entry).
      exists tail. split; [reflexivity|]. inversion entry; subst. now constructor.
    + destruct (eqb (Byte.to_nat tag) 2) eqn:mem.
      * identify tag mem. intros hit valid.
        destruct (resource_recovers Memories n bs _ _ hit valid) as (tail & -> & entry).
        exists tail. split; [reflexivity|]. inversion entry; subst. now constructor.
      * destruct (eqb (Byte.to_nat tag) 3) eqn:glob; [|discriminate].
        identify tag glob. intros hit _.
        destruct (global_recovers bs _ _ hit) as (t & w & tail & -> & -> & entry).
        exists tail. split; [reflexivity|now constructor].
Qed.

Lemma import_recovers check n : recovers (external check n) (external_bytes check n).
Proof.
  intros bs x rest. unfold external, cond.
  destruct (name check (bytes bs)) as [[source more]|] eqn:src; [|discriminate].
  destruct (text_recovers _ _ _ _ src) as [mid [-> source_ok]].
  destruct (name check (bytes mid)) as [[key suffix]|] eqn:field; [|discriminate].
  destruct (text_recovers _ _ _ _ field) as [ds [-> key_ok]].
  destruct (descriptor (bytes ds)) as [[d rs]|] eqn:desc; [|discriminate].
  destruct (ContextDecoding.valid n d) eqn:valid; [|discriminate].
  destruct (descriptor_recovers _ _ _ _ desc valid) as [tail [-> entry]].
  intros [= <- <-]. exists tail. split; [reflexivity|econstructor; eauto].
Qed.

Lemma definition_recovers k xs input d :
  ContextDecoding.definition k (option_map bytes input) xs = Some d -> resources k xs input d.
Proof.
  unfold ContextDecoding.definition, cond.
  destruct (Functions.vector _ _) as [ds|] eqn:parsed; [|discriminate].
  destruct (ltb 1 (ContextDecoding.count k xs + length ds)) eqn:limit; [discriminate|].
  apply Nat.ltb_ge in limit.
  assert (forall ys, Functions.vector (ContextDecoding.resource k) (option_map bytes input) = Some ys ->
      Forall (fun y => ContextDecoding.valid 0 y = true) ys ->
      counted (sequence (local_resource k)) input ys) as typed.
  { clear ds parsed limit. intros ys hit ok.
    assert (recovers (ContextDecoding.resource k) (fun bs y tail =>
      ContextDecoding.valid 0 y = true -> local_resource k bs y tail)) as recover.
    { intros bs y rest read.
      destruct (resource_valid _ _ _ _ read) as [_ [tail ->]].
      exists tail. split; [reflexivity|]. intros valid.
      destruct (resource_recovers _ _ _ _ _ read valid) as [suffix [eq entry]].
      now apply bytes_inj in eq; subst. }
    apply (vector_recovers _ _ _ _ recover) in hit.
    destruct hit; [constructor|]. econstructor; [eassumption|].
    clear H. induction H0; [constructor|]. inversion ok; subst. econstructor; eauto. }
  destruct ds as [|y [|z ys]].
  - intros [= <-]. split; [now apply typed; [|constructor]|exact limit].
  - destruct (ContextDecoding.valid 0 y) eqn:valid; [|discriminate].
    intros [= <-]. split; [apply typed; [assumption|now repeat constructor]|exact limit].
  - cbn [length] in limit. lia.
Qed.

Lemma literal_recovers types t op bs n :
  ModuleContext.width types t (Byte.to_nat op) (bytes bs) = Some n ->
  n <= length bs -> literal_bytes types t op (firstn n bs).
Proof.
  unfold ModuleContext.width, cond. destruct (eqb (Byte.to_nat op) 35) eqn:get.
  - identify op get. destruct (nth_error types (IndexDecoding.index (bytes bs))) as [u|] eqn:idx;
      [|discriminate].
    destruct (eqb t u && ltb 0 u) eqn:ok; [|discriminate].
    apply Bool.andb_true_iff in ok as [same pos]. apply Nat.eqb_eq in same. subst t.
    intros hit _. pose proof (proj2 (field_cut _ _ hit) []) as valid.
    rewrite app_nil_r in valid. econstructor; [exact valid|exact idx|now apply Nat.ltb_lt].
  - repeat match goal with
    | |- context [if ?c && ?d then _ else _] =>
        destruct (c && d) eqn:case;
        [apply Bool.andb_true_iff in case as [tag ty]; identify op tag;
          apply Nat.eqb_eq in ty; subst t|clear case]
    end; try discriminate.
    1,2: intros hit _; econstructor; apply IntegerFields.parsed;
      exact (proj1 (proj2 (cut_width _ _ _ _ hit))).
    all: intros [= <-] bound; constructor; now rewrite firstn_length, Nat.min_l.
Qed.

Lemma delimiter bs n : nth_error (bytes bs) n = Some 11 ->
  n <= length bs /\ bs = firstn n bs ++ x0b :: skipn (n+1) bs.
Proof.
  unfold bytes. rewrite nth_error_map. destruct (nth_error bs n) as [b|] eqn:hit; [|discriminate].
  intros [= eq]. apply (f_equal Byte.of_nat) in eq. rewrite Byte.of_to_nat in eq.
  injection eq as ->. revert bs hit. induction n; intros [|x bs] hit; try discriminate.
  - injection hit as ->. split; [lia|reflexivity].
  - destruct (IHn bs hit) as [bound same]. cbn [length firstn Nat.add skipn app].
    split; [lia|now f_equal].
Qed.

Lemma constant_recovers types t bs op raw rest :
  constant types t (bytes bs) = Some (op,raw,rest) ->
  exists tag field tail, bs = tag :: field ++ x0b :: tail /\
    op = Byte.to_nat tag /\ raw = bytes field /\ rest = bytes tail /\ literal_bytes types t tag field.
Proof.
  destruct bs as [|tag bs]; [discriminate|].
  change (bytes (tag :: bs)) with (Byte.to_nat tag :: bytes bs).
  unfold constant, cond. destruct (ModuleContext.width _ _ _ _) as [n|] eqn:len; [|discriminate].
  destruct (nth_error (bytes bs) n) as [b|] eqn:end_at; [|discriminate].
  destruct (eqb b 11) eqn:ok; [|discriminate]. apply Nat.eqb_eq in ok. subst b.
  destruct (delimiter _ _ end_at) as [bound layout].
  intros [= <- <- <-]. exists tag,(firstn n bs),(skipn (n+1) bs).
  split; [now f_equal|]. unfold take, drop, bytes. rewrite firstn_map, skipn_map.
  repeat split. exact (literal_recovers _ _ _ _ _ len bound).
Qed.

Lemma global_entry_recovers types : recovers (init types) (initializer_bytes types).
Proof.
  intros bs x suffix. unfold init.
  destruct (descriptor (3 :: bytes bs)) as [[d rs]|] eqn:desc; [|discriminate].
  destruct (global_recovers _ _ _ desc) as (t & w & rest & -> & -> & ty).
  destruct (constant _ _ _) as [[[op raw] tail]|] eqn:hit; [|discriminate].
  destruct (constant_recovers _ _ _ _ _ _ hit) as (tag & field & after & -> & -> & -> & -> & valid).
  intros [= <- <-]. exists after. split; [reflexivity|now constructor].
Qed.

Lemma export_recovers check m :
  recovers (exported check (counts (linked m)) (defined_counts m)) (export_bytes check m).
Proof.
  intros bs x rest. unfold exported, cond.
  destruct (name check (bytes bs)) as [[label suffix]|] eqn:hit; [|discriminate].
  destruct (text_recovers _ _ _ _ hit) as [[|kind mid] [-> named]]; [discriminate|].
  change (bytes (kind :: mid)) with (Byte.to_nat kind :: bytes mid).
  cbn beta iota.
  destruct (read (bytes mid)) as [[i rs]|] eqn:idx; [|discriminate].
  destruct (read_suffix _ _ _ idx) as [tail ->].
  destruct (ltb _ _) eqn:bound; [|discriminate].
  intros [= <- <-]. exists tail. split; [reflexivity|].
  econstructor; [exact named|exact idx|now apply Nat.ltb_lt].
Qed.

Lemma exports_recover check m input xs :
  exports check (counts (linked m)) (defined_counts m) (option_map bytes input) = Some xs ->
  counted (sequence (export_bytes check m)) input xs /\ NoDup (map label xs).
Proof.
  unfold exports. destruct (Functions.vector _ _) as [ys|] eqn:parsed; [|discriminate].
  intros hit. destruct (unique _ _ _ hit (NoDup_nil _)) as [-> nd].
  split; [exact (vector_recovers _ _ _ _ (export_recovers _ _) parsed)|exact nd].
Qed.

Lemma start_recovers m funcs input x :
  I.function_types (signatures m) (imported m) (declarations m) =
    map (fun tf => Some (I.tags_of tf)) funcs ->
  start (signatures m) (linked m) (declarations m) (option_map bytes input) = Some x ->
  start_bytes funcs input x.
Proof.
  intros types. destruct input as [bs|]; [|intros [= <-]; constructor].
  cbn [option_map start]. destruct (read (bytes bs)) as [[i [|b rest]]|] eqn:idx; try discriminate.
  unfold ModuleValidation.index, I.index. unfold imported in types.
  rewrite types, nth_error_map. destruct (nth_error funcs i) as [[args results]|] eqn:found;
    [|discriminate].
  destruct args,results; try discriminate. intros [= <-]. now constructor.
Qed.

Lemma indices_recover limit n bs xs rest :
  refs limit n (bytes bs) = Some (xs,rest) ->
  exists tail, rest = bytes tail /\ length xs = n /\ IndexDecoding.fields bs xs tail /\
    Forall (fun i => i < limit) xs.
Proof.
  revert bs xs rest. induction n as [|n ih]; intros bs xs rest.
  - intros [= <- <-]. exists bs. repeat constructor.
  - cbn [refs]. destruct (read (bytes bs)) as [[i rs]|] eqn:idx; [|discriminate].
    destruct (read_suffix _ _ _ idx) as [mid ->]. unfold cond.
    destruct (ltb i limit) eqn:ok; [|discriminate]. apply Nat.ltb_lt in ok.
    destruct (refs limit n _) as [[ys suffix]|] eqn:hit; [|discriminate].
    intros [= <- <-]. destruct (ih _ _ _ hit) as (tail & -> & len & entries & valid).
    exists tail. split; [reflexivity|]. split; [cbn [length]; now rewrite len|].
    split; [econstructor; eauto|now constructor].
Qed.

Lemma elements_recover limit : recovers (functions_in limit) (element_indices limit).
Proof.
  intros bs xs rest. unfold functions_in.
  destruct (read (bytes bs)) as [[n rs]|] eqn:size; [|discriminate].
  destruct (read_suffix _ _ _ size) as [mid ->]. intros hit.
  destruct (indices_recover _ _ _ _ _ hit) as (tail & -> & <- & indices & valid).
  exists tail. split; [reflexivity|econstructor; eauto].
Qed.

Lemma data_recovers : recovers CodeSection.vector data_bytes.
Proof.
  intros bs xs rest hit. destruct (vector_sound _ _ _ hit) as (raw & tail & frame & -> & ->).
  exists tail. split; [reflexivity|now exists raw].
Qed.

Lemma segment_recovers types n p payload :
  recovers p payload -> recovers (segment p types (ltb 0 n)) (segment_bytes types n payload).
Proof.
  intros recover bs x rest. unfold segment, cond.
  destruct (read (bytes bs)) as [[[|i] rs]|] eqn:idx; try discriminate.
  destruct (read_suffix _ _ _ idx) as [mid ->].
  destruct (ltb 0 n) eqn:has; [|discriminate]. apply Nat.ltb_lt in has.
  destruct (constant _ _ _) as [[[op raw] suffix]|] eqn:hit; [|discriminate].
  destruct (constant_recovers _ _ _ _ _ _ hit) as (tag & field & after & -> & -> & -> & -> & valid).
  destruct (p _) as [[ys tail]|] eqn:entries; [|discriminate].
  destruct (recover _ _ _ entries) as [final [-> layout]]. intros [= <- <-].
  exists final. split; [reflexivity|econstructor; eauto].
Qed.

Lemma import_typing tfs imps ins :
  module_imports_typer tfs imps = Some ins ->
  Forall2 (fun imp t => module_import_typing
    (Build_t_context tfs [] [] [] [] [] [] None) (imp_desc imp) t = true) imps ins.
Proof.
  unfold module_imports_typer. rewrite <- list_extra.those_those0.
  revert ins. induction imps as [|imp imps ih]; intros ins.
  - intros [= <-]. constructor.
  - cbn [map list_extra.those0].
    destruct (module_import_typer _ _) as [ty|] eqn:ok; [|discriminate].
    destruct (list_extra.those0 _) as [ts|] eqn:more; [|discriminate].
    intros [= <-]. constructor; [|now apply ih].
    unfold module_import_typer in ok. unfold module_import_typing. cbn [tc_types_t].
    destruct (imp_desc imp) as [i|tab|mem|g].
    + destruct (ssrnat.leq _ _) eqn:bound; [|discriminate].
      destruct (nth_error tfs i); [|discriminate]. injection ok as <-. apply eqtype.eq_refl.
    + destruct (module_tab_typing _) eqn:valid; [|discriminate].
      injection ok as <-. now rewrite eqtype.eq_refl.
    + destruct (module_mem_typing _) eqn:valid; [|discriminate].
      injection ok as <-. now rewrite eqtype.eq_refl.
    + injection ok as <-. apply eqtype.eq_refl.
Qed.

(* This is the same layout for which SectionPayloads.accepted proves
   completeness. Recover it even when the body checker rejects. *)
Lemma recover_layout check input m x tfs fs fts defs ins :
  signatures m = map I.tags_of tfs ->
  I.declarations fs fts = declarations m ->
  gather_m_f_types tfs fs = Some fts ->
  module_imports_typer tfs (imported m) = Some ins ->
  bodies m = map flatten defs ->
  section_layout check input m x tfs defs ->
  exists xs, encoding check input m x tfs fts defs ins xs.
Proof.
  intros sigs decl types imports bodies_ok (xs & frame & types_ok & functions & code &
      (imps & tabs & mems & globals) & exports & starts & elems & data).
  cbn [selected ModuleFraming.exports ModuleFraming.start ModuleFraming.elements data_segments]
    in exports, starts, elems, data.
  rewrite sigs,map_length in imps.
  pose proof (vector_valid _ _ _ _ (external_valid _ _) imps) as wf.
  destruct (import_types _ _ _ wf) as (ts & typed & _ & _ & src).
  fold (imported m) in typed. rewrite imports in typed. injection typed as <-.
  rewrite src in globals, elems, data.
  destruct (exports_recover _ m _ _ exports) as [names unique].
  exists xs. constructor; try assumption.
  - exact (vector_recovers _ _ _ _ (import_recovers _ _) imps).
  - now apply import_typing.
  - rewrite <- decl. now apply gathered.
  - now apply definition_recovers.
  - now apply definition_recovers.
  - exact (vector_recovers _ _ _ _ (global_entry_recovers _) globals).
  - eapply start_recovers; [|exact starts]. rewrite sigs, <- decl.
    exact (proj1 (proj2 (proj2 (I.import_lists _ _ [] _ _ _ types imports)))).
  - exact (vector_recovers _ _ _ _ (segment_recovers _ _ _ _ (elements_recover _)) elems).
  - exact (vector_recovers _ _ _ _ (segment_recovers _ _ _ _ data_recovers) data).
Qed.

Theorem decoded_validation check input m x :
  decode check (bytes input) = Some (m,x) ->
  exists xs tfs fs gs fts defs ins es ds outs,
    let wasm := build m tfs fs gs es ds x in
    let valid := seq.all (validate tfs fs gs (imported m) (tabs m) (mems m) fts) defs in
    encoding check input m x tfs fts defs ins xs /\
    Forall2 same_function defs fs /\
    Forall2 (ModuleContext.corresponds (ext_t_globs ins)) (variables m) gs /\
    Forall2 (element_match (ext_t_globs ins)) (elements x) es /\
    Forall2 (data_match (ext_t_globs ins)) (data x) ds /\
    (valid = true <-> exists inputs outputs, module_typing wasm inputs outputs) /\
    (forall inputs outputs, module_typing wasm inputs outputs -> inputs = ins /\ outputs = outs).
Proof.
  intros hit.
  destruct (module_validation _ _ _ _ hit) as (tfs & fs & gs & fts & defs & ins & es & ds & outs &
    sigs & decl & types & imports & body & paired & glob & elem & dat & _ & layout & checked).
  destruct (recover_layout _ _ _ _ _ _ _ _ _ sigs decl types imports body layout) as [xs encoded].
  exists xs,tfs,fs,gs,fts,defs,ins,es,ds,outs. do 5 (split; [assumption|]).
  now apply validation_exact.
Qed.

Theorem encoding_exact input m x :
  decode UnicodeNames.utf8 (bytes input) = Some (m,x) <->
  exists xs tfs fts defs ins, encoding UnicodeNames.utf8 input m x tfs fts defs ins xs.
Proof.
  split.
  - intros hit. destruct (decoded_validation _ _ _ _ hit) as
      (xs & tfs & fs & gs & fts & defs & ins & es & ds & outs & layout & _).
    now exists xs,tfs,fts,defs,ins.
  - intros (xs & tfs & fts & defs & ins & layout).
    apply assembly_complete. exact (section_acceptance _ _ _ _ _ _ _ _ _ layout).
Qed.

Print Assumptions decoded_validation.
Print Assumptions encoding_exact.
