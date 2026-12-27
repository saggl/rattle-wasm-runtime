(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith NArith Lia.
From Wasm Require Import datatypes operations instantiation_spec instantiation_func.
From Proof Require Import IndexDecoding FunctionBridge BodyStream CodeSection FunctionSections
  ModuleFraming ContextDecoding ModuleContext ModuleValidation SectionPayloads.
From Proof Require ModuleExecution ModuleEncoding ImportResolution ModuleCompleteness.
Import ListNotations.
Local Opaque Nat.pow Nat.div Nat.modulo.

Lemma same_field bs i j rest tail :
  field_at bs i rest -> field_at bs j tail -> i = j /\ rest = tail.
Proof. unfold field_at. intros -> [= -> eq]. now apply bytes_inj in eq. Qed.

Lemma same_fields bs xs ys rest tail :
  IndexDecoding.fields bs xs rest -> IndexDecoding.fields bs ys tail -> length xs = length ys ->
  xs = ys /\ rest = tail.
Proof.
  intros first. revert ys tail. induction first as [bs|bs i mid xs rest head _ ih];
    intros ys tail second len; inversion second as [|bs0 j next ys0 tail0 read more]; subst; try discriminate.
  - now split.
  - injection len as len. destruct (same_field _ _ _ _ _ head read) as [-> ->].
    destruct (ih _ _ more len) as [-> ->]. now split.
Qed.

Lemma same_row {X} ns (values : list X) op x y :
  NoDup ns -> row ns values op x -> row ns values op y -> x = y.
Proof.
  intros unique. revert values. induction unique as [|n ns absent _ ih];
    intros [|v values]; try contradiction.
  intros [left|left] [right|right]; [congruence| | |eapply ih; eauto].
  - injection left as -> _. apply in_combine_l in right. contradiction.
  - injection right as -> _. apply in_combine_l in left. contradiction.
Qed.

(* The pinned parser does not cover every table immediate or store.
   Use the field grammar and opcode table directly for these classes. *)
Lemma identifies op bs i : instruction op bs i ->
  (op = 14 /\ exists ids d, i = BI_br_table ids d /\ IndexDecoding.table_bytes bs ids d) \/
  (40 <= op <= 62 /\ exists a off f, i = f (N.of_nat a) (N.of_nat off) /\
    argument bs a off /\ access_at op f) \/
  (op <> 14 /\ (op < 40 \/ 62 < op) /\ FunctionBridge.parse op bs = Some i).
Proof.
  intros encoded. pose proof encoded as shape. destruct shape.
  all: try solve [right; right; split; [discriminate|]; split; [lia|];
    apply instruction_parse; [exact encoded|now split]].
  - left. split; [reflexivity|]. now exists ids,d.
  { destruct H0 as [[= <- <-]|[[= <- <-]|[[= <- <-]|[[= <- <-]|[[= <- <-]|[]]]]]].
    all: right; right; split; [discriminate|]; split; [lia|]; apply instruction_parse;
      [exact encoded|now split]. }
  - right; left. split; [unfold access_at,row in H0; apply in_combine_l,in_seq in H0; lia|]. now exists a,off,f.
  - right; right. pose proof (proj2 (proj2 (numeric_parse _ _ H))) as parsed.
    unfold FunctionBridge.numeric,row in H; apply in_combine_l,in_seq in H. split; [lia|]. split; [lia|exact parsed].
Qed.

Theorem unique_instruction op bs i j :
  instruction op bs i -> instruction op bs j -> i = j.
Proof.
  intros a b. destruct (identifies _ _ _ a) as [[op1 t1]|[[op1 m1]|[op1 [range p1]]]];
    destruct (identifies _ _ _ b) as [[op2 t2]|[[op2 m2]|[op2 [range' p2]]]];
    try lia; try congruence.
  - destruct t1 as (ids & d & -> & mid & last & n & xs & x).
    destruct t2 as (ids' & d' & -> & mid' & last' & n' & ys & y).
    destruct (same_field _ _ _ _ _ n n') as [len ->].
    destruct (same_fields _ _ _ _ _ xs ys len) as [-> ->].
    now rewrite (proj1 (same_field _ _ _ _ _ x y)).
  - destruct m1 as (al & off & f & -> & (mid & x & y) & hit).
    destruct m2 as (al' & off' & g & -> & (mid' & x' & y') & hit').
    destruct (same_field _ _ _ _ _ x x') as [-> ->].
    rewrite (proj1 (same_field _ _ _ _ _ y y')).
    now rewrite (same_row _ _ _ _ _ (seq_NoDup _ _) hit hit').
Qed.

Lemma unique_body tree xs ys :
  FunctionBridge.corresponds tree xs -> FunctionBridge.corresponds tree ys -> xs = ys.
Proof.
  intros first. revert ys. induction first; intros other second; inversion second; subst.
  - reflexivity.
  - f_equal; [eapply unique_instruction; eassumption|auto].
  - f_equal; auto.
  - f_equal; auto.
Qed.

Lemma paired {X Y} (rel : X -> Y -> Prop) xs ys zs :
  (forall x a b, rel x a -> rel x b -> a = b) ->
  Forall2 rel xs ys -> Forall2 rel xs zs -> ys = zs.
Proof.
  intros unique first. revert zs. induction first; intros zs second; inversion second; subst;
    [reflexivity|f_equal; eauto].
Qed.

Lemma same_functions defs xs ys :
  Forall2 same_function defs xs -> Forall2 same_function defs ys -> xs = ys.
Proof.
  apply paired. intros x a b first second. destruct first. inversion second; subst.
  f_equal. eapply unique_body; eassumption.
Qed.

Lemma tags_injective {A B} (f : A -> B) xs ys :
  (forall a b, f a = f b -> a = b) -> map f xs = map f ys -> xs = ys.
Proof.
  intros inject. revert ys. induction xs; intros [|y ys]; try discriminate; [reflexivity|].
  intros [= head tail]. f_equal; auto.
Qed.

Lemma same_layout params bs xs tree rest ys tree' tail :
  entry_layout params bs xs tree rest -> entry_layout params bs ys tree' tail ->
  xs = ys /\ tree = tree' /\ rest = tail.
Proof.
  intros [payload mid input framed size groups body] [payload' mid' input' framed' size' groups' body'].
  pose proof (vector_complete _ _ _ framed) as read.
  rewrite (vector_complete _ _ _ framed') in read. injection read as payload_eq tail_eq.
  apply bytes_inj in payload_eq,tail_eq. subst payload' tail.
  destruct (same_field _ _ _ _ _ size size') as [len ->].
  apply groups_complete in groups,groups'. rewrite len,groups' in groups.
  injection groups as tags _ code.
  apply bytes_inj in code. subst input'.
  apply tags_injective in tags.
  2: { intros [n t] [m u]. destruct t,u; cbn [I.group_tags fst snd]; intros [= ->]; reflexivity. }
  subst ys. apply exact_body in body,body'. split; [reflexivity|]. split; congruence.
Qed.

Lemma same_entries ds input defs other :
  entries ds input defs -> entries ds input other -> defs = other.
Proof.
  intros first. revert other. induction first; intros other second; inversion second; subst.
  - reflexivity.
  - match goal with
    | a : entry_layout _ _ _ _ _, b : entry_layout _ _ _ _ _ |- _ =>
        destruct (same_layout _ _ _ _ _ _ _ _ a b) as [-> [-> ->]]
    end. f_equal. auto.
Qed.

Lemma same_section ds input defs other :
  section ds input defs -> section ds input other -> defs = other.
Proof.
  intros first second. destruct first; inversion second; subst.
  - eapply same_entries; eassumption.
  - match goal with
    | a : field_at _ _ _, b : field_at _ _ _ |- _ =>
        destruct (same_field _ _ _ _ _ a b) as [_ ->]
    end. eapply same_entries; eassumption.
Qed.

Lemma same_code input xs ys :
  ModuleFraming.format UnicodeNames.utf8 true input xs ->
  ModuleFraming.format UnicodeNames.utf8 true input ys ->
  ModuleFraming.lookup 10 xs = ModuleFraming.lookup 10 ys.
Proof.
  intros a b.
  pose proof (proj2 (container_exact _ _ _ (selected xs)) (ex_intro _ xs (conj a eq_refl))) as first.
  pose proof (proj2 (container_exact _ _ _ (selected ys)) (ex_intro _ ys (conj b eq_refl))) as second.
  assert (selected xs = selected ys) as eq by congruence.
  apply (f_equal ModuleFraming.code) in eq.
  cbn [selected ModuleFraming.code] in eq.
  destruct (ModuleFraming.lookup 10 xs), (ModuleFraming.lookup 10 ys); try discriminate;
    [|reflexivity]. injection eq as eq. now apply bytes_inj in eq; subst.
Qed.

Lemma same_layouts input source extra ts fts defs ins xs ts' fts' defs' ins' ys :
  encoding UnicodeNames.utf8 input source extra ts fts defs ins xs ->
  encoding UnicodeNames.utf8 input source extra ts' fts' defs' ins' ys ->
  ts = ts' /\ fts = fts' /\ defs = defs' /\ ins = ins'.
Proof.
  intros a b.
  pose proof (eq_trans (eq_sym (type_tags _ _ _ _ _ _ _ _ _ a)) (type_tags _ _ _ _ _ _ _ _ _ b)) as tags.
  apply tags_injective in tags.
  2: { intros [ps rs] [qs ss]. cbn [I.tags_of]. intros [= args returns].
       apply ImportResolution.tag_injective in args,returns. now subst. }
  subst ts'. split; [reflexivity|]. split.
  - eapply paired; [|exact (function_types _ _ _ _ _ _ _ _ _ a)|exact (function_types _ _ _ _ _ _ _ _ _ b)].
    intros d x y [left _] [right _]. congruence.
  - split.
    + pose proof (code_bytes _ _ _ _ _ _ _ _ _ a) as first.
      rewrite (same_code _ _ _ (framed_module _ _ _ _ _ _ _ _ _ a)
        (framed_module _ _ _ _ _ _ _ _ _ b)) in first.
      exact (same_section _ _ _ _ first (code_bytes _ _ _ _ _ _ _ _ _ b)).
    + pose proof (ModuleCompleteness.imports_complete _ _ _ (imported_types _ _ _ _ _ _ _ _ _ a)) as x.
      pose proof (ModuleCompleteness.imports_complete _ _ _ (imported_types _ _ _ _ _ _ _ _ _ b)) as y.
      congruence.
Qed.

Lemma same_global ts x a b :
  ModuleContext.corresponds ts x a -> ModuleContext.corresponds ts x b -> a = b.
Proof.
  destruct x as [[[t mut] op] raw],a as [[m k] code],b as [[n l] other].
  intros (_ & _ & tag & (i & first & instr) & _) (_ & _ & tag' & (j & second & instr') & _).
  cbn [modglob_init] in first,second.
  rewrite (unique_instruction _ _ _ _ instr instr') in first. subst code other.
  rewrite <- tag in tag'. destruct m,n,k,l; try discriminate; reflexivity.
Qed.

Lemma same_offset ts op raw a b : offset ts op raw a -> offset ts op raw b -> a = b.
Proof.
  intros (_ & _ & g & first & <-) (_ & _ & h & second & <-).
  now rewrite (same_global _ _ _ _ first second).
Qed.

(* All fields used by the validator and by instantiation are fixed by
   the same input. This also applies to a module that fails validation. *)
Theorem unique_representation input m x ts fs gs es ds fts defs ins
    m' x' ts' fs' gs' es' ds' fts' defs' ins' :
  ModuleExecution.representation input m x ts fs gs es ds fts defs ins ->
  ModuleExecution.representation input m' x' ts' fs' gs' es' ds' fts' defs' ins' ->
  (m,x,ts,fs,gs,es,ds,fts,defs,ins) = (m',x',ts',fs',gs',es',ds',fts',defs',ins').
Proof.
  intros [[xs a] funcs globals elems data] [[ys b] funcs' globals' elems' data'].
  assert (ModuleValidation.decode UnicodeNames.utf8 (bytes input) = Some (m,x)) as first.
  { apply ModuleEncoding.encoding_exact. now exists xs,ts,fts,defs,ins. }
  assert (ModuleValidation.decode UnicodeNames.utf8 (bytes input) = Some (m',x')) as second.
  { apply ModuleEncoding.encoding_exact. now exists ys,ts',fts',defs',ins'. }
  rewrite first in second. injection second as <- <-.
  destruct (same_layouts _ _ _ _ _ _ _ _ _ _ _ _ _ a b) as [<- [<- [<- <-]]].
  pose proof (same_functions _ _ _ funcs funcs') as eq. subst fs'.
  pose proof (paired _ _ _ _ (same_global _) globals globals') as eq. subst gs'.
  assert (es = es') as same.
  { eapply paired; [|exact elems|exact elems'].
    intros [[[i op] raw] ids] e e' (code & _ & ok & ->) (code' & _ & ok' & ->).
    now rewrite (same_offset _ _ _ _ _ ok ok'). }
  subst es'. assert (ds = ds') as same.
  { eapply paired; [|exact data|exact data'].
    intros [[[i op] raw] bs] d d' (code & _ & ok & _ & _ & ->) (code' & _ & ok' & _ & _ & ->).
    now rewrite (same_offset _ _ _ _ _ ok ok'). }
  now subst ds'.
Qed.

Definition represents input wasm :=
  exists m x ts fs gs es ds fts defs ins,
    ModuleExecution.representation input m x ts fs gs es ds fts defs ins /\
    wasm = ModuleValidation.build m ts fs gs es ds x.

Theorem unique_module input wasm other :
  represents input wasm -> represents input other -> wasm = other.
Proof.
  intros (m & x & ts & fs & gs & es & ds & fts & defs & ins & a & ->)
    (m' & x' & ts' & fs' & gs' & es' & ds' & fts' & defs' & ins' & b & ->).
  pose proof (unique_representation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b) as eq.
  now injection eq as <- <- <- <- <- <- <- _ _ _.
Qed.

Print Assumptions unique_module.
