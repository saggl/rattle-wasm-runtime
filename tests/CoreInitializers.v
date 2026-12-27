(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Strings.Byte Arith Lia NArith.
From Wasm Require Import datatypes operations typing properties typing_inversion instantiation_spec
  instantiation_func type_checker.
From Proof Require Import IndexDecoding FunctionBridge ContextDecoding ModuleContext ModuleValidation.
From Proof Require FunctionSections CoreInstructions CoreFunctions SectionPayloads.
Import ListNotations.
Module C := CoreInstructions.
Module F := CoreFunctions.
Module P := SectionPayloads.
Local Opaque Nat.pow Nat.div Nat.modulo.

(* Core 1.0 §5.5.9, §5.5.12 and §5.5.14 use the expression grammar for
   initializers. It is typing, not syntax, that limits them to one push. *)
Inductive global_entry : F.entry_type module_glob :=
| global_def t (w : bool) body code tail :
    C.sequence x0b body code ->
    global_entry (C.type_byte t :: (if w then x01 else x00) :: body ++ tail)
      (Build_module_glob (Build_global_type (if w then MUT_mut else MUT_immut) t) code) tail.

Inductive element_entry : F.entry_type module_element :=
| elem bs i body code after ids rest tail :
    C.u32 bs i (body ++ after) -> C.sequence x0b body code ->
    C.u32 after (length ids) rest -> C.indices rest ids tail ->
    element_entry bs (Build_module_element (Mk_tableidx i) code (map Mk_funcidx ids)) tail.

Inductive data_entry : F.entry_type module_data :=
| dat bs i body code after data tail :
    C.u32 bs i (body ++ after) -> C.sequence x0b body code -> F.framed after data tail ->
    data_entry bs (Build_module_data (Mk_memidx i) code data) tail.

Definition constant gs code := const_exprs (initial_context gs) code = true.

Lemma height gs ctx code :
  constant gs code ->
  forall ps rs, be_typing ctx code (Tf ps rs) -> length rs = length ps + length code.
Proof.
  induction code as [|i rest ih]; intros allowed ps rs typed.
  - apply empty_typing in typed. subst. cbn. lia.
  - destruct (C.split_code _ _ _ _ _ typed) as (ts & head & tail).
    apply Bool.andb_true_iff in allowed as [first more].
    rewrite (ih more _ _ tail). cbn [length].
    destruct i; try discriminate first.
    + apply Get_global_typing in head as (t & _ & -> & _). rewrite app_length. cbn. lia.
    + apply BI_const_typing in head as ->. rewrite app_length. cbn. lia.
Qed.

Lemma literal gs ctx more op raw i t :
  tc_global ctx = gs ++ more ->
  C.atom op raw i -> const_expr (initial_context gs) i = true ->
  be_typing ctx [i] (Tf [] [t]) ->
  exists b, op = Byte.to_nat b /\ P.literal_bytes (map source_tag gs) (StackTyping.tag t) b raw /\
    forall m, module_glob_type_checker (initial_context gs)
      (Build_module_glob (Build_global_type m t) [i]) = true.
Proof.
  intros globals ins allowed typed. destruct ins; try discriminate allowed.
  - destruct H0 as [[= <- <-]|[[= <- <-]|[[= <- <-]|[[= <- <-]|[[= <- <-]|[]]]]]];
      try discriminate allowed.
    apply Bool.andb_true_iff in allowed as [bound immutable].
    apply Get_global_typing in typed as (u & hit & eq & _). injection eq as <-.
    apply (ssrbool.elimT ssrnat.ltP) in bound. cbn [initial_context tc_global] in bound,immutable.
    rewrite globals,nth_error_app1 in hit by assumption.
    destruct (nth_error gs i) as [[[|] ty]|] eqn:found; try discriminate.
    injection hit as <-. exists x23. split; [reflexivity|]. split.
    + eapply P.get_import with (i:=i); [now apply C.field_exact| |destruct ty; cbn; lia].
      now rewrite nth_error_map,found.
    + intros m. exact (reference _ _ _ found).
  - apply in_combine_r in H1. cbn [C.memory_ops C.packed_loads map app In] in H1.
    repeat destruct H1 as [<-|H1]; first [discriminate|contradiction].
  - apply BI_const_typing in typed. injection typed as ->. exists x41. split; [reflexivity|].
    split; [econstructor; exact H|reflexivity].
  - apply BI_const_typing in typed. injection typed as ->. exists x42. split; [reflexivity|].
    split; [econstructor; exact H|reflexivity].
  - apply BI_const_typing in typed. injection typed as ->. exists x43. split; [reflexivity|].
    split; [now constructor|reflexivity].
  - apply BI_const_typing in typed. injection typed as ->. exists x44. split; [reflexivity|].
    split; [now constructor|reflexivity].
  - apply in_combine_r in H.
    assert (all : forallb (fun j => negb (const_expr (initial_context gs) j)) C.numeric_ops = true)
      by reflexivity.
    apply forallb_forall with (x:=i) in all; [now rewrite allowed in all|exact H].
Qed.

Lemma compiled gs ctx more body code t m :
  tc_global ctx = gs ++ more ->
  C.sequence x0b body code -> constant gs code -> be_typing ctx code (Tf [] [t]) ->
  exists b raw, body = b :: raw ++ [x0b] /\
    P.literal_bytes (map source_tag gs) (StackTyping.tag t) b raw /\
    corresponds gs (StackTyping.tag t,is_mut (Build_global_type m t),Byte.to_nat b,bytes raw)
      (Build_module_glob (Build_global_type m t) code).
Proof.
  intros globals encoded allowed typed.
  pose proof (height _ _ _ allowed _ _ typed) as len.
  destruct code as [|i [|j rest]]; try discriminate len.
  apply Bool.andb_true_iff in allowed as [first _].
  inversion encoded; subst; try discriminate first.
  2: { match goal with
    | valid : In _ [x02;x03;x04] |- _ => destruct valid as [<-|[<-|[<-|[]]]]; discriminate
    end. }
  match goal with
    | last : C.sequence _ _ [] |- _ => inversion last; subst
  end.
  match goal with
    | a : C.atom _ _ _ |- _ =>
      destruct (literal _ _ _ _ _ _ _ globals a first typed) as (b' & same & grammar & check);
      apply C.same_byte in same; subst b'; apply C.atom_exact in a
  end.
  eexists _,_. split; [reflexivity|]. split; [exact grammar|].
  cbn [corresponds]. rewrite unpack_bytes. split; [reflexivity|]. split.
  - inversion grammar; subst; cbn; lia.
  - split; [reflexivity|]. split; [now exists i|apply check].
Qed.

(* Lift a per-entry proof to a whole vector, preserving the count, the
   order, and the empty suffix of a present section. *)
Lemma project {X Y} (a : F.entry_type X) (b : F.entry_type Y)
    (legal : X -> Prop) (rel : Y -> X -> Prop) input xs :
  (forall bs x tail, a bs x tail -> legal x -> exists y, b bs y tail /\ rel y x) ->
  F.vector a input xs -> Forall legal xs ->
  exists ys, FunctionSections.counted (P.sequence b) input ys /\ Forall2 rel ys xs.
Proof.
  intros each raw valid. destruct raw as [|bs rest xs size entries].
  - exists []. split; constructor.
  - assert (exists ys, P.sequence b rest ys /\ Forall2 rel ys xs) as (ys & encoded & pairs).
    { clear size. induction entries as [|input x tail xs entry more ih].
      - exists []. split; constructor.
      - inversion valid; subst. destruct (each _ _ _ entry ltac:(assumption)) as (y & head & pair).
        destruct (ih ltac:(assumption)) as (ys & after & related).
        exists (y::ys). split; [econstructor; eauto|now constructor]. }
    exists ys. split; [|assumption]. apply FunctionSections.Supplied with rest; [|assumption].
    rewrite (paired_length _ _ _ pairs). now apply C.field_exact.
Qed.

Lemma recover {X Y} (a : F.entry_type X) (b : F.entry_type Y)
    (legal : X -> Prop) (rel : Y -> X -> Prop) input ys xs :
  (forall bs x y tail, b bs y tail -> rel y x -> a bs x tail /\ legal x) ->
  FunctionSections.counted (P.sequence b) input ys -> Forall2 rel ys xs ->
  F.vector a input xs /\ Forall legal xs.
Proof.
  intros each raw pairs. destruct raw as [|bs rest ys size entries].
  - inversion pairs. split; constructor.
  - rewrite (paired_length _ _ _ pairs) in size.
    assert (P.sequence a rest xs /\ Forall legal xs) as [encoded valid].
    { clear size. revert xs pairs. induction entries as [|input y tail ys entry more ih];
        intros xs pairs; inversion pairs as [|y' x ys' rest pair rest_pairs]; subst.
      - split; constructor.
      - destruct (each _ _ _ _ entry pair) as [head ok].
        destruct (ih _ rest_pairs). split; [econstructor; eauto|now constructor]. }
    split; [apply F.present with rest; [now apply C.field_exact|assumption]|assumption].
Qed.

Definition legal_global gs g := module_glob_typing (initial_context gs) g (modglob_type g).

Lemma globals gs input defs :
  F.vector global_entry input defs -> Forall (legal_global gs) defs ->
  exists xs, FunctionSections.counted (P.sequence (P.initializer_bytes (map source_tag gs))) input xs /\
    Forall2 (corresponds gs) xs defs.
Proof.
  apply project. intros bs x tail entry. destruct entry as [t w body code tail encoded]. intros [allowed [_ typed]].
  destruct (compiled gs (initial_context gs) [] _ _ t (if w then MUT_mut else MUT_immut)
    ltac:(cbn [initial_context tc_global]; now rewrite app_nil_r) encoded allowed typed)
    as (op & raw & -> & literal & pair).
  exists (StackTyping.tag t,w,Byte.to_nat op,bytes raw).
  split; [|now destruct w]. cbn [app]. rewrite <- app_assoc.
  eapply P.initialize; [|exact literal].
  replace (StackTyping.tag t) with (Byte.to_nat (C.type_byte t)) by (now destruct t).
  apply P.global_type_entry. destruct t; cbn [C.type_byte In]; auto.
Qed.

Lemma origin gs tag w op raw g :
  corresponds gs (tag,w,op,bytes raw) g ->
  forall b, Byte.to_nat b = op ->
  C.sequence x0b (b :: raw ++ [x0b]) (modglob_init g) /\
  constant gs (modglob_init g) /\ TypingBridge.Indexed.global_info (modglob_type g) = (tag,w).
Proof.
  intros (_ & _ & same & (i & init & ins) & checked) b <-.
  destruct g. unfold module_glob_type_checker in checked. apply Bool.andb_true_iff in checked as [ok _].
  split; [|auto]. rewrite init. rewrite unpack_bytes in ins.
  constructor; [now apply C.atom_exact|constructor].
Qed.

Lemma read_globals gs input xs defs :
  FunctionSections.counted (P.sequence (P.initializer_bytes (map source_tag gs))) input xs ->
  Forall2 (corresponds gs) xs defs -> F.vector global_entry input defs.
Proof.
  intros bytes_ok paired.
  refine (proj1 (recover global_entry _ (fun _ => True) _ _ _ _ _ bytes_ok paired)).
  intros bs [[m t] code] x tail entry. destruct entry as [bs tag w op raw tail ty lit]. intros pair. split; [|exact I].
  destruct (origin _ _ _ _ _ _ pair op eq_refl) as (encoded & _ & info).
  inversion ty as [b mut rest allowed]; subst.
  cbn [modglob_init] in encoded. change (op :: raw ++ x0b :: tail) with (op :: raw ++ [x0b] ++ tail). rewrite app_assoc.
  change ((StackTyping.tag t,is_mut (Build_global_type m t)) = (Byte.to_nat b,w)) in info.
  injection info as tag_eq <-.
  replace b with (C.type_byte t) by (apply C.same_byte; rewrite <- tag_eq; now destruct t).
  destruct m; [exact (global_def _ false _ _ tail encoded)|exact (global_def _ true _ _ tail encoded)].
Qed.

Lemma compile_offset gs ctx more body code :
  tc_global ctx = gs ++ more -> C.sequence x0b body code ->
  constant gs code -> be_typing ctx code (Tf [] [T_i32]) ->
  exists b raw, body = b :: raw ++ [x0b] /\
    P.literal_bytes (map source_tag gs) 127 b raw /\ offset gs (Byte.to_nat b) (bytes raw) code.
Proof.
  intros globals encoded allowed typed.
  destruct (compiled _ _ _ _ _ _ MUT_immut globals encoded allowed typed)
    as (op & raw & -> & lit & pair).
  exists op,raw. split; [reflexivity|]. split; [assumption|].
  split; [now rewrite unpack_bytes|]. split; [inversion lit; subst; auto|].
  exists (Build_module_glob (Build_global_type MUT_immut T_i32) code). now split.
Qed.

Lemma read_offset gs b raw code :
  offset gs (Byte.to_nat b) (bytes raw) code ->
  C.sequence x0b (b :: raw ++ [x0b]) code /\ constant gs code.
Proof.
  intros (_ & _ & g & matches & <-).
  destruct (origin _ _ _ _ _ _ matches b eq_refl) as (encoded & allowed & _). auto.
Qed.

Definition legal_element gs ctx e := constant gs (modelem_offset e) /\ module_elem_typing ctx e.
Definition legal_data gs ctx d := constant gs (moddata_offset d) /\ module_data_typing ctx d.

Lemma elements gs ctx more input defs :
  tc_global ctx = gs ++ more -> length (tc_table ctx) <= 1 ->
  F.vector element_entry input defs -> Forall (legal_element gs ctx) defs ->
  exists xs, FunctionSections.counted (P.sequence (P.segment_bytes (map source_tag gs)
    (length (tc_table ctx)) (P.element_indices (length (tc_func_t ctx))))) input xs /\
    Forall2 (element_match gs) xs defs.
Proof.
  intros globals single. apply project. intros bs e tail entry.
  destruct entry as [bs i body code after ids rest tail index expr size items].
  intros [allowed [_ [typed [bound init]]]]. apply (ssrbool.elimT ssrnat.ltP) in bound.
  assert (i = 0) as -> by lia.
  destruct (compile_offset _ _ _ _ _ globals expr allowed typed) as (op & raw & -> & lit & pair).
  exists (0,Byte.to_nat op,bytes raw,ids). split; [|now exists code].
  apply P.segment_entry with after; [exact bound| |exact lit|].
  - apply C.field_exact in index. cbn [app] in index. now rewrite <- app_assoc in index.
  - apply P.element_vector with rest; [now apply C.field_exact|now apply C.fields_exact|].
    clear -init. induction ids; [constructor|].
    apply Bool.andb_true_iff in init as [head tail]. constructor; [exact (ssrbool.elimT ssrnat.ltP head)|auto].
Qed.

Lemma data gs ctx more input defs :
  tc_global ctx = gs ++ more -> length (tc_memory ctx) <= 1 ->
  F.vector data_entry input defs -> Forall (legal_data gs ctx) defs ->
  exists xs, FunctionSections.counted (P.sequence (P.segment_bytes (map source_tag gs)
    (length (tc_memory ctx)) P.data_bytes)) input xs /\ Forall2 (data_match gs) xs defs.
Proof.
  intros globals single. apply project. intros bs d tail entry.
  destruct entry as [bs i body code after data tail index expr frame].
  intros [allowed [_ [typed bound]]]. apply (ssrbool.elimT ssrnat.ltP) in bound.
  assert (i = 0) as -> by lia.
  destruct (compile_offset _ _ _ _ _ globals expr allowed typed) as (op & raw & -> & lit & pair).
  apply F.framed_exact in frame. exists (0,Byte.to_nat op,bytes raw,bytes data). split.
  - apply P.segment_entry with after; [exact bound| |exact lit|now exists data].
    apply C.field_exact in index. cbn [app] in index. now rewrite <- app_assoc in index.
  - exists code. rewrite unpack_bytes. split; [reflexivity|]. split; [exact pair|].
    split; [reflexivity|]. split; [|reflexivity]. unfold bytes. rewrite map_length.
    exact (read_bound _ _ _ frame).
Qed.

Lemma read_elements gs nt nf input xs defs :
  FunctionSections.counted (P.sequence (P.segment_bytes (map source_tag gs)
    nt (P.element_indices nf))) input xs -> Forall2 (element_match gs) xs defs ->
  F.vector element_entry input defs /\ Forall (fun e => constant gs (modelem_offset e)) defs.
Proof.
  apply recover. intros bs e x tail entry.
  destruct entry as [bs op raw after ids tail bound index lit items].
  intros (code & _ & pair & ->).
  destruct (read_offset _ _ _ _ pair) as [expr allowed]. split; [|exact allowed].
  destruct items as [after rest ids tail size fields valid].
  eapply elem with (after:=after) (rest:=rest); [|exact expr|now apply C.field_exact|now apply C.fields_exact].
  apply C.field_exact. cbn [app]. now rewrite <- app_assoc.
Qed.

Lemma read_data gs nm input xs defs :
  FunctionSections.counted (P.sequence (P.segment_bytes (map source_tag gs)
    nm P.data_bytes)) input xs -> Forall2 (data_match gs) xs defs ->
  F.vector data_entry input defs /\ Forall (fun d => constant gs (moddata_offset d)) defs.
Proof.
  apply recover. intros bs d x tail entry.
  destruct entry as [bs op raw after data tail bound index lit [payload [frame ->]]].
  intros (code & _ & pair & _ & _ & ->). rewrite unpack_bytes.
  destruct (read_offset _ _ _ _ pair) as [expr allowed]. split; [|exact allowed].
  eapply dat with (after:=after); [|exact expr|now apply F.framed_exact].
  apply C.field_exact. cbn [app]. now rewrite <- app_assoc.
Qed.
