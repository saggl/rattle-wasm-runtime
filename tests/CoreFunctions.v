(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Strings.Byte Arith Lia.
From Wasm Require Import datatypes operations typing instantiation_spec.
From Proof Require Import IndexDecoding FunctionBridge BodyStream CodeSection FunctionSections.
From Proof Require CoreInstructions SectionPayloads ModuleCompleteness.
Import ListNotations.
Module C := CoreInstructions.
Local Opaque Nat.pow Nat.div Nat.modulo.

(* Core 1.0 §5.1.3, §5.5.4, §5.5.6 and §5.5.13. An absent vector section
   represents an empty list. A present one consumes its whole payload. *)
Definition stream := list Byte.byte.
Definition entry_type X := stream -> X -> stream -> Prop.
Inductive vector {X} (R : entry_type X) : option stream -> list X -> Prop :=
| missing : vector R None []
| present input rest xs :
    C.u32 input (length xs) rest -> SectionPayloads.sequence R rest xs ->
    vector R (Some input) xs.

Definition framed input field tail := C.u32 input (length field) (field ++ tail).
Inductive signature : entry_type function_type :=
| arrow bs ps mid rs tail :
    framed bs (map C.type_byte ps) mid -> framed mid (map C.type_byte rs) tail ->
    signature (x60 :: bs) (Tf ps rs) tail.

Definition type_id f := let 'Mk_typeidx i := modfunc_type f in i.
Definition declarations input fs := vector C.u32 input (map type_id fs).

Inductive groups : nat -> stream -> list value_type -> stream -> Prop :=
| nil_groups tail : groups 0 tail [] tail
| cons_group bs n t rest k locals tail :
    C.u32 bs n (C.type_byte t :: rest) -> groups k rest locals tail ->
    groups (S k) bs (repeat t n ++ locals) tail.

Inductive function_code : entry_type module_func :=
| code bs field tail k raw locals body i code :
    framed bs field tail -> C.u32 field k raw ->
    groups k raw locals body -> length locals < 2 ^ 32 ->
    C.sequence x0b body code ->
    function_code bs (Build_module_func (Mk_typeidx i) locals code) tail.

Lemma counted_exact {X} (R : entry_type X) input xs :
  vector R input xs <-> counted (SectionPayloads.sequence R) input xs.
Proof.
  split.
  - intros [|bs rest ys size entries]; [constructor|].
    apply Supplied with rest; [now apply C.field_exact|assumption].
  - intros [|bs rest ys size entries]; [constructor|].
    apply present with rest; [now apply C.field_exact|assumption].
Qed.

Lemma framed_exact bs field tail :
  framed bs field tail <-> CodeSection.framed bs field tail.
Proof. exact (C.field_exact _ _ _). Qed.

Lemma tags ts : bytes (map C.type_byte ts) = map StackTyping.tag ts.
Proof. induction ts as [|[] ts ih]; cbn [bytes map]; now rewrite ?ih. Qed.

Definition single tf := let 'Tf _ rs := tf in length rs <= 1.

Lemma signatures bs ts :
  SectionPayloads.sequence signature bs ts /\ Forall single ts <-> type_entries bs ts.
Proof.
  split.
  - intros [layout core]. induction layout as [|input t tail ts head more ih]; [constructor|].
    inversion core; subst. destruct head as [bs ps mid rs tail args results].
    econstructor; [apply framed_exact; exact args|apply tags|apply framed_exact; exact results|
      apply tags|apply small_length; assumption|auto].
  - intros types. induction types as [|input ps rest rs tail args results ts first left second right small
      more [layout valid]]; [split; constructor|].
    rewrite <- tags in left,right. apply bytes_inj in left,right. subst ps rs.
    split; [econstructor; [econstructor; apply framed_exact; eassumption|assumption]|].
    constructor; [now apply small_length|assumption].
Qed.

Theorem type_section input ts :
  vector signature input ts /\ Forall single ts <-> counted type_entries input ts.
Proof.
  split.
  - intros [[|bs rest types size entries] core]; [constructor|].
    apply Supplied with rest; [now apply C.field_exact|now apply signatures].
  - intros raw. destruct raw as [|bs tail ts size defs]; [split; constructor|].
    apply signatures in defs as [entries core].
    split; [apply present with tail; [now apply C.field_exact|assumption]|assumption].
Qed.

Lemma ids_exact bs ids :
  SectionPayloads.sequence C.u32 bs ids <-> FunctionSections.indices bs ids.
Proof.
  unfold FunctionSections.indices. rewrite <- C.fields_exact. split.
  - induction 1; [constructor|econstructor; eassumption].
  - intros entries. remember (@nil Byte.byte) as tail.
    induction entries; subst; [constructor|econstructor; eauto].
Qed.

Theorem function_section input fs :
  declarations input fs <-> counted FunctionSections.indices input (map type_id fs).
Proof.
  unfold declarations. generalize (map type_id fs) as ids. intros ids. split.
  - intros [|bs rest nums size entries]; [constructor|].
    apply Supplied with rest; [now apply C.field_exact|now apply ids_exact].
  - intros [|bs rest nums size entries]; [constructor|].
    apply present with rest; [now apply C.field_exact|now apply ids_exact].
Qed.

Lemma grouped k bs ts tail :
  groups k bs ts tail ->
  forall total, total + length ts < 2 ^ 32 ->
  exists xs, length xs = k /\ I.flatten_groups xs = ts /\ CodeSection.locals total bs xs tail.
Proof.
  intros encoded. induction encoded as [tail|bs n t rest k locals tail head more ih]; intros total bound.
  - exists []. split; [reflexivity|]. split; constructor.
  - rewrite app_length,repeat_length in bound.
    destruct (ih (total+n) ltac:(lia)) as (xs & <- & <- & valid).
    exists ((n,t)::xs). split; [reflexivity|]. split; [reflexivity|].
    apply LocalGroup with (b:=C.type_byte t) (rest:=rest);
      [now apply C.field_exact|now destruct t|lia|assumption].
Qed.

Lemma ungroup total bs xs tail :
  CodeSection.locals total bs xs tail -> total < 2 ^ 32 ->
  groups (length xs) bs (I.flatten_groups xs) tail /\ total + count xs < 2 ^ 32.
Proof.
  intros encoded. induction encoded as [total input|total bs n b rest t xs input field tag bound more ih];
    intros small.
  - split; [constructor|change (total + 0 < 2 ^ 32); lia].
  - assert (b = C.type_byte t) as ->.
    { apply C.same_byte. pose proof (local_tag b) as ok. rewrite tag in ok.
      destruct (BodyStream.tags _) eqn:valid; [|discriminate].
      injection ok as <-. now destruct t. }
    destruct (ih bound) as [raw enough]. rewrite count_cons. split; [|lia].
    apply cons_group with (rest:=rest); [now apply C.field_exact|assumption].
Qed.

Lemma linked_type ctx i locals body ps rs :
  module_func_typing ctx (Build_module_func (Mk_typeidx i) locals body) (Tf ps rs) ->
  nth_error (tc_types_t ctx) i = Some (Tf ps rs) /\
  be_typing (FunctionTyping.function_context ctx ps locals rs) body (Tf [] rs).
Proof.
  intros [bound [same typed]]. split; [|exact typed].
  rewrite (nth_error_nth' _ (Tf [] []) (ssrbool.elimT ssrnat.ltP bound)).
  now rewrite (ssrbool.elimT eqtype.eqP same).
Qed.

Lemma code_entries ctx bs fs fts :
  Forall2 (module_func_typing ctx) fs fts ->
  SectionPayloads.sequence function_code bs fs ->
  exists defs, CodeSection.entries (I.declarations fs fts) bs defs /\
    Forall2 same_function defs fs /\ Forall2 (resolved (tc_types_t ctx)) (I.declarations fs fts) fts /\
    map fst (I.declarations fs fts) = map type_id fs.
Proof.
  intros typed. revert bs.
  induction typed as [|f [ps rs] fs fts valid more ih]; intros bs entries.
  - inversion entries. exists []. repeat split; constructor.
  - inversion entries as [|input g tail gs head rest]; subst.
    destruct head as [bs field tail k raw locals body i code frame size groups bound expr].
    destruct (linked_type _ _ _ _ _ _ valid) as [hit legal].
    destruct (grouped _ _ _ _ groups 0 bound) as (xs & <- & <- & raw_groups).
    destruct (C.typed_layout _ _ _ expr (or_introl eq_refl) _ _ _ legal) as (tree & found & linked).
    destruct (ih _ rest) as (defs & bodies & pairs & indices & ids).
    exists (Function i xs tree :: defs). split.
    + apply CodeSection.Next with (tail:=tail); [|assumption].
      apply Body with (payload:=field) (rest:=raw) (input:=body);
        [now apply framed_exact|now apply C.field_exact|assumption|].
      change (layout (length (map StackTyping.tag ps) + length (I.flatten_groups xs)) tree 11 body).
      rewrite map_length, <- app_length.
      exact found.
    + split; [constructor; [now constructor|assumption]|]. split.
      * constructor; [now split|assumption].
      * cbn [I.declarations map combine type_id fst modfunc_type]. now f_equal.
Qed.

Lemma recover_entries ds bs defs fs :
  CodeSection.entries ds bs defs -> Forall2 same_function defs fs ->
  SectionPayloads.sequence function_code bs fs /\
  map fst ds = map type_id fs /\ length ds = length fs.
Proof.
  intros entries. revert fs.
  induction entries as [|i ps rs ds bs tail xs tree defs layout more ih];
    intros fs pairs; inversion pairs as [|d f rest gs pair links]; subst.
  - split; [constructor|auto].
  - inversion pair as [j ys t instrs corr]; subst.
    destruct (ih _ links) as (encoded & ids & size).
    destruct layout as [field raw body frame count declared expr].
    destruct (ungroup _ _ _ _ declared ltac:(apply Nat.neq_0_lt_0,Nat.pow_nonzero; discriminate)) as [groups bound].
    split.
    + econstructor; [|exact encoded].
      eapply code with (field:=field) (raw:=raw) (k:=length xs) (body:=body); [apply framed_exact; exact frame|apply C.field_exact; exact count|
        exact groups|exact bound|].
      eapply C.layout_sequence; [exact expr|exact corr|reflexivity].
    + cbn [map type_id modfunc_type fst length]. now rewrite ids,size.
Qed.

Lemma no_entries ds defs : CodeSection.entries ds [] defs -> ds = [] /\ defs = [].
Proof.
  inversion 1; subst; [auto|].
  match goal with
    | body : entry_layout _ [] _ _ _ |- _ => inversion body; subst
  end.
  match goal with
    | frame : CodeSection.framed [] _ _ |- _ => discriminate frame
  end.
Qed.

Theorem code_section ctx input fs fts :
  Forall2 (module_func_typing ctx) fs fts -> vector function_code input fs ->
  exists defs, section (I.declarations fs fts) input defs /\ Forall2 same_function defs fs /\
    Forall2 (resolved (tc_types_t ctx)) (I.declarations fs fts) fts /\
    map fst (I.declarations fs fts) = map type_id fs.
Proof.
  intros typed raw. destruct raw as [|bs tail xs size entries].
  - inversion typed; subst. exists []. repeat split; constructor; constructor.
  - destruct (code_entries _ _ _ _ typed entries) as (defs & layout & pairs & rest).
    exists defs. split; [|auto]. apply Present with tail; [|assumption].
    apply C.field_exact. rewrite (proj2 (proj2 (recover_entries _ _ _ _ layout pairs))). assumption.
Qed.

Theorem read_code ds input defs fs :
  section ds input defs -> Forall2 same_function defs fs ->
  vector function_code input fs /\ map fst ds = map type_id fs.
Proof.
  intros layout pairs. destruct layout as [defs entries|bs rest defs prefix entries].
  - destruct (no_entries _ _ entries) as [-> ->]. inversion pairs; subst. split; constructor.
  - destruct (recover_entries _ _ _ _ entries pairs) as (raw & same & size).
    split; [apply present with rest; [apply C.field_exact; now rewrite <- size|exact raw]|assumption].
Qed.

Print Assumptions code_section.
Print Assumptions read_code.
