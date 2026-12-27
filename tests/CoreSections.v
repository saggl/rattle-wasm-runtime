(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Strings.Byte Arith Lia.
From Wasm Require Import datatypes operations instantiation_spec instantiation_func.
From Proof Require Import IndexDecoding FunctionSections ModuleFraming ContextDecoding ModuleContext ModuleValidation.
From Proof Require CoreInstructions CoreFunctions SectionPayloads UnicodeNames.
Import ListNotations.
Module C := CoreInstructions.
Module F := CoreFunctions.
Module P := SectionPayloads.
Local Opaque Nat.pow Nat.div Nat.modulo.

(* Core 1.0 §5.5. Custom sections have a name followed by arbitrary
   bytes. They can occur even after the data section. *)
Definition name bs ns tail :=
  exists raw cs, F.framed bs raw tail /\ ns = bytes raw /\ UnicodeNames.spelling cs ns.

Inductive sections : nat -> F.stream -> list part -> Prop :=
| done lo : sections lo [] []
| custom lo bs body tail key data rest :
    F.framed bs body tail -> name body key data -> sections lo tail rest ->
    sections lo (x00 :: bs) ((0,body)::rest)
| standard lo tag bs body tail rest :
    lo <= Byte.to_nat tag <= 11 -> F.framed bs body tail ->
    sections (S (Byte.to_nat tag)) tail rest ->
    sections lo (tag :: bs) ((Byte.to_nat tag,body)::rest).

Definition container input xs := exists bs, input = header ++ bs /\ sections 1 bs xs.

Lemma name_exact bs ns tail :
  name bs ns tail <-> P.text UnicodeNames.utf8 bs ns tail.
Proof.
  split.
  - intros (raw & cs & frame & eq & encoded). exists raw.
    split; [now apply F.framed_exact|]. split; [assumption|apply UnicodeNames.utf8_exact; eauto].
  - intros (raw & frame & eq & encoded). apply UnicodeNames.utf8_exact in encoded as [cs words].
    exists raw,cs. split; [now apply F.framed_exact|auto].
Qed.

Lemma container_exact input xs : container input xs <-> format UnicodeNames.utf8 true input xs.
Proof.
  split; intros (bs & -> & layout); exists bs; split; [reflexivity| |reflexivity|].
  - remember 1 as lo in layout |- *. assert (1 <= lo) as pos by lia. clear Heqlo. revert pos.
    induction layout; intros pos; [constructor| |].
    + apply Custom with tail; [now apply F.framed_exact| |auto].
      intros _. apply name_exact in H0 as (raw & prefix & -> & text). now exists raw,data.
    + apply Standard with tail; [lia|lia|now apply F.framed_exact|apply IHlayout; lia].
  - induction layout; [constructor| |].
    + destruct (H0 eq_refl) as (raw & data & prefix & text).
      apply custom with (key:=bytes raw) (data:=data) (tail:=tail);
        [now apply F.framed_exact|apply name_exact; now exists raw|assumption].
    + apply standard with tail; [lia|now apply F.framed_exact|assumption].
Qed.

(* Size limits here include the Core validity conditions on the range
   and page count. Imported function indices and the four export indices
   are unconstrained until the WasmCert typing derivation is supplied. *)
Inductive limits : F.stream -> nat -> option nat -> F.stream -> Prop :=
| minimum bs lo tail : C.u32 bs lo tail -> limits (x00::bs) lo None tail
| maximum bs lo mid hi tail : C.u32 bs lo mid -> C.u32 mid hi tail -> lo <= hi ->
    limits (x01::bs) lo (Some hi) tail.

Definition pages lo hi := lo <= 65536 /\ forall cap, hi = Some cap -> cap <= 65536.
Inductive descriptor : F.entry_type desc :=
| function bs i tail : C.u32 bs i tail -> descriptor (x00::bs) (Func i) tail
| table bs lo hi tail : limits bs lo hi tail -> descriptor (x01::x70::bs) (Table lo hi) tail
| memory bs lo hi tail : limits bs lo hi tail -> pages lo hi ->
    descriptor (x02::bs) (Memory lo hi) tail
| global bs t w tail : P.global_type_bytes bs t w tail -> descriptor (x03::bs) (Global t w) tail.

Inductive external : F.entry_type item_type :=
| entry bs key mid field rest d tail :
    name bs key mid -> name mid field rest -> descriptor rest d tail ->
    external bs (key,field,d) tail.

Inductive resource : kind -> F.entry_type desc :=
| tab bs lo hi tail : limits bs lo hi tail -> resource Tables (x70::bs) (Table lo hi) tail
| mem bs lo hi tail : limits bs lo hi tail -> pages lo hi -> resource Memories bs (Memory lo hi) tail.

Inductive export_entry : F.entry_type export :=
| named_export bs key k mid i tail :
    name bs key (k::mid) -> Byte.to_nat k < 4 -> C.u32 mid i tail ->
    export_entry bs (key,Byte.to_nat k,i) tail.

Inductive start : option F.stream -> option nat -> Prop :=
| none : start None None
| at_index bs i : C.u32 bs i [] -> start (Some bs) (Some i).

Lemma limits_exact bs lo hi tail : limits bs lo hi tail <-> P.limits bs lo hi tail.
Proof.
  split; intros rule; destruct rule as [bs lo tail field|bs lo mid hi tail first second ordered];
    [constructor|eapply P.capped with mid|constructor|eapply maximum with mid];
    first [now apply C.field_exact|assumption].
Qed.

Lemma vector_map {X} (a b : F.entry_type X) input xs :
  (forall bs x tail, a bs x tail -> b bs x tail) ->
  F.vector a input xs -> F.vector b input xs.
Proof.
  intros each raw. destruct raw as [|bs rest xs size entries]; [constructor|].
  apply F.present with rest; [assumption|].
  clear size. induction entries; [constructor|econstructor; eauto].
Qed.

Lemma typed_vector {X Y Z} (a b : F.entry_type X) (f : X -> Z) (typed : Z -> Y -> Prop) input xs ys :
  (forall bs x tail y, a bs x tail -> typed (f x) y -> b bs x tail) ->
  F.vector a input xs -> Forall2 typed (map f xs) ys -> counted (P.sequence b) input xs.
Proof.
  intros each raw. destruct raw as [|bs rest xs size entries]; [constructor|].
  intros pairs. apply Supplied with rest; [now apply C.field_exact|].
  clear size. revert ys pairs. induction entries; intros ys pairs; inversion pairs; subst;
    [constructor|econstructor; eauto].
Qed.

Theorem import_section ctx input items ins :
  F.vector external input items ->
  Forall2 (fun imp t => module_import_typing ctx (imp_desc imp) t = true) (map import_of items) ins ->
  counted (P.sequence (P.external_bytes UnicodeNames.utf8 (length (tc_types_t ctx)))) input items.
Proof.
  intros raw pairs.
  eapply typed_vector; [|exact raw|exact pairs].
  intros bs x tail y enc. destruct enc as [bs key mid field rest d tail first second desc].
  apply name_exact in first,second.
  intros valid. eapply P.import_entry; [exact first|exact second|].
  destruct desc.
  - apply P.function_desc; [now apply C.field_exact|].
    destruct y; try discriminate. apply Bool.andb_true_iff in valid as [bound _].
    exact (ssrbool.elimT ssrnat.ltP bound).
  - constructor. now apply limits_exact.
  - destruct H0. constructor; [now apply limits_exact|assumption..].
  - now constructor.
Qed.

Lemma read_imports n input items :
  counted (P.sequence (P.external_bytes UnicodeNames.utf8 n)) input items ->
  F.vector external input items.
Proof.
  rewrite <- F.counted_exact. apply vector_map.
  intros bs x tail enc. destruct enc as [bs key mid field rest d tail first second desc].
  apply entry with mid rest; [now apply name_exact|now apply name_exact|].
  destruct desc.
  - constructor. now apply C.field_exact.
  - constructor. now apply limits_exact.
  - constructor; [now apply limits_exact|now split].
  - now constructor.
Qed.

Lemma resource_exact k input d :
  F.vector (resource k) input (as_list d) <->
  counted (P.sequence (P.local_resource k)) input (as_list d).
Proof.
  rewrite <- F.counted_exact. split; apply vector_map; intros bs x tail rule; destruct rule;
    constructor; first [now apply limits_exact|unfold pages in *; tauto].
Qed.

Theorem export_section ctx m input items outs :
  sizes ctx (counts (linked m)) (defined_counts m) ->
  F.vector export_entry input items ->
  Forall2 (fun exp t => module_export_typing ctx (modexp_desc exp) t = true) (map export_of items) outs ->
  counted (P.sequence (P.export_bytes UnicodeNames.utf8 m)) input items.
Proof.
  intros [f [t [mem g]]] raw pairs.
  eapply typed_vector; [|exact raw|exact pairs].
  intros bs x tail y enc. destruct enc as [bs key k mid i tail first tag idx].
  intros valid. apply P.export_entry with mid; [now apply name_exact|now apply C.field_exact|].
  unfold total. destruct (Byte.to_nat k) as [|[|[|[|n]]]]; [rewrite <- f|rewrite <- t|
    rewrite <- mem|rewrite <- g|lia]; destruct y; try discriminate;
    apply Bool.andb_true_iff in valid as [bound _]; exact (ssrbool.elimT ssrnat.ltP bound).
Qed.

Lemma read_exports m input items :
  counted (P.sequence (P.export_bytes UnicodeNames.utf8 m)) input items ->
  F.vector export_entry input items.
Proof.
  rewrite <- F.counted_exact. apply vector_map. intros bs x tail enc.
  destruct enc as [bs key mid k i tail first idx bound].
  apply named_export with mid; [now apply name_exact| |now apply C.field_exact].
  destruct (Byte.to_nat k) as [|[|[|[|n]]]]; try lia. destruct n; change (i < 0) in bound; lia.
Qed.

Lemma start_section ctx input id :
  start input id -> pred_option (module_start_typing ctx) (option_map start_of id) = true ->
  P.start_bytes (tc_func_t ctx) input id.
Proof.
  intros raw ok. destruct raw; [constructor|]. apply P.has_start; [now apply C.field_exact|].
  apply Bool.andb_true_iff in ok as [_ test]. cbn [start_of modstart_func] in test.
  destruct (nth_error (tc_func_t ctx) i); [|discriminate].
  now rewrite (ssrbool.elimT eqtype.eqP test).
Qed.

Lemma read_start funcs input id : P.start_bytes funcs input id -> start input id.
Proof. intros [|bs i field typed]; [constructor|constructor; now apply C.field_exact]. Qed.
