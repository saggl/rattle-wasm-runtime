(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Strings.Byte Arith Lia NArith ZArith.
From Wasm Require Import datatypes operations typing typing_inversion.
From Proof Require Import IndexDecoding FunctionBridge BodyStream.
From Proof Require StackTyping IntegerFields.
Import ListNotations.
Local Opaque Nat.pow Nat.div Nat.modulo.

(* Core 1.0 §5.4. The rows below specify constructors in opcode order.
   Compare the whole table against WasmCert once, independently of
   decoding or type checking a particular expression. *)
Definition int_relations t :=
  BI_testop t TO_eqz :: map (fun op => BI_relop t (Relop_i op))
    [ROI_eq; ROI_ne; ROI_lt SX_S; ROI_lt SX_U; ROI_gt SX_S; ROI_gt SX_U;
     ROI_le SX_S; ROI_le SX_U; ROI_ge SX_S; ROI_ge SX_U].
Definition float_relations t :=
  map (fun op => BI_relop t (Relop_f op)) [ROF_eq; ROF_ne; ROF_lt; ROF_gt; ROF_le; ROF_ge].
Definition int_ops t :=
  map (fun op => BI_unop t (Unop_i op)) [UOI_clz; UOI_ctz; UOI_popcnt] ++
  map (fun op => BI_binop t (Binop_i op))
    [BOI_add; BOI_sub; BOI_mul; BOI_div SX_S; BOI_div SX_U; BOI_rem SX_S; BOI_rem SX_U;
     BOI_and; BOI_or; BOI_xor; BOI_shl; BOI_shr SX_S; BOI_shr SX_U; BOI_rotl; BOI_rotr].
Definition float_ops t :=
  map (fun op => BI_unop t (Unop_f op))
    [UOF_abs; UOF_neg; UOF_ceil; UOF_floor; UOF_trunc; UOF_nearest; UOF_sqrt] ++
  map (fun op => BI_binop t (Binop_f op))
    [BOF_add; BOF_sub; BOF_mul; BOF_div; BOF_min; BOF_max; BOF_copysign].
Definition convert dest src :=
  [BI_cvtop dest CVO_convert src (Some SX_S); BI_cvtop dest CVO_convert src (Some SX_U)].
(* WasmCert uses Some SX_U to denote i32.wrap_i64. *)
Definition numeric_ops :=
  int_relations T_i32 ++ int_relations T_i64 ++
  float_relations T_f32 ++ float_relations T_f64 ++
  int_ops T_i32 ++ int_ops T_i64 ++ float_ops T_f32 ++ float_ops T_f64 ++
  [BI_cvtop T_i32 CVO_convert T_i64 (Some SX_U)] ++ convert T_i32 T_f32 ++ convert T_i32 T_f64 ++
  convert T_i64 T_i32 ++ convert T_i64 T_f32 ++ convert T_i64 T_f64 ++
  convert T_f32 T_i32 ++ convert T_f32 T_i64 ++ [BI_cvtop T_f32 CVO_convert T_f64 None] ++
  convert T_f64 T_i32 ++ convert T_f64 T_i64 ++ [BI_cvtop T_f64 CVO_convert T_f32 None] ++
  [BI_cvtop T_i32 CVO_reinterpret T_f32 None; BI_cvtop T_i64 CVO_reinterpret T_f64 None;
   BI_cvtop T_f32 CVO_reinterpret T_i32 None; BI_cvtop T_f64 CVO_reinterpret T_i64 None].

Definition numeric_code op i := In (op,i) (combine (seq 69 123) numeric_ops).

Lemma option_rows {X} (ns : list nat) (xs : list X) op x :
  In (op,x) (combine ns xs) <-> In (op,Some x) (combine ns (map (@Some X) xs)).
Proof.
  revert xs. induction ns as [|n ns ih]; intros [|y ys]; cbn [combine map In]; try tauto.
  rewrite <- ih. split; intros [same|rest]; try (now right); left; congruence.
Qed.

Lemma numeric_exact op i : numeric_code op i <-> numeric op (Some i).
Proof.
  assert (table : StackTyping.instructions = map (@Some basic_instruction) numeric_ops)
    by (vm_compute; reflexivity).
  unfold numeric_code,numeric,row. rewrite table.
  apply option_rows.
Qed.

Definition u32 bs i tail :=
  exists raw, bs = raw ++ tail /\ IntegerFields.leb128 false 32 raw (Z.of_nat i).
Inductive indices : list Byte.byte -> list nat -> list Byte.byte -> Prop :=
| no_indices bs : indices bs [] bs
| next_index bs i mid ids tail :
    u32 bs i mid -> indices mid ids tail -> indices bs (i::ids) tail.

Definition variable_ops i := [BI_get_local i; BI_set_local i; BI_tee_local i;
                               BI_get_global i; BI_set_global i].
Definition packed_loads t p :=
  [BI_load t (Some (p,SX_S)); BI_load t (Some (p,SX_U))].
Definition memory_ops :=
  map (fun t => BI_load t None) [T_i32;T_i64;T_f32;T_f64] ++
  packed_loads T_i32 Tp_i8 ++ packed_loads T_i32 Tp_i16 ++
  packed_loads T_i64 Tp_i8 ++ packed_loads T_i64 Tp_i16 ++ packed_loads T_i64 Tp_i32 ++
  map (fun t => BI_store t None) [T_i32;T_i64;T_f32;T_f64] ++
  map (fun p => BI_store T_i32 (Some p)) [Tp_i8;Tp_i16] ++
  map (fun p => BI_store T_i64 (Some p)) [Tp_i8;Tp_i16;Tp_i32].

Definition bits bs := fold_right (fun b n => (Z.of_nat (Byte.to_nat b) + 256 * n)%Z) 0%Z bs.

(* Plain instructions have no context-dependent premises. In particular
   the local indices are just unsigned fields. *)
Inductive atom : nat -> list Byte.byte -> basic_instruction -> Prop :=
| unreachable : atom 0 [] BI_unreachable
| nop : atom 1 [] BI_nop
| drop : atom 26 [] BI_drop
| select : atom 27 [] BI_select
| return_ : atom 15 [] BI_return
| br bs i : u32 bs i [] -> atom 12 bs (BI_br i)
| br_if bs i : u32 bs i [] -> atom 13 bs (BI_br_if i)
| br_table bs mid last ids d :
    u32 bs (length ids) mid -> indices mid ids last -> u32 last d [] ->
    atom 14 bs (BI_br_table ids d)
| call bs i : u32 bs i [] -> atom 16 bs (BI_call i)
| indirect bs i : u32 bs i [x00] -> atom 17 bs (BI_call_indirect i)
| variable bs i op ins :
    u32 bs i [] -> In (op,ins) (combine (seq 32 5) (variable_ops i)) -> atom op bs ins
| size : atom 63 [x00] BI_current_memory
| grow : atom 64 [x00] BI_grow_memory
| access bs mid a off op f :
    u32 bs a mid -> u32 mid off [] -> In (op,f) (combine (seq 40 23) memory_ops) ->
    atom op bs (f (N.of_nat a) (N.of_nat off))
| i32_const bs z : IntegerFields.leb128 true 32 bs z ->
    atom 65 bs (BI_const (VAL_int32 (Wasm_int.Int32.repr z)))
| i64_const bs z : IntegerFields.leb128 true 64 bs z ->
    atom 66 bs (BI_const (VAL_int64 (Wasm_int.Int64.repr z)))
| f32_const bs : length bs = 4 ->
    atom 67 bs (BI_const (VAL_float32 (Floats.Float32.of_bits (Integers.Int.repr (bits bs)))))
| f64_const bs : length bs = 8 ->
    atom 68 bs (BI_const (VAL_float64 (Floats.Float.of_bits (Integers.Int64.repr (bits bs)))))
| number op i : numeric_code op i -> atom op [] i.

Lemma fields_exact bs ids tail :
  indices bs ids tail <-> IndexDecoding.fields bs ids tail.
Proof.
  split.
  - intros a. induction a.
    + exact (IndexDecoding.no_fields _).
    + apply more_fields with (mid:=mid); [exact (proj2 (IntegerFields.exact_index _ _ _) H)|exact IHa].
  - intros a. induction a.
    + exact (no_indices _).
    + apply next_index with (mid:=mid); [exact (proj1 (IntegerFields.exact_index _ _ _) H)|exact IHa].
Qed.

Lemma bits_exact bs : bits bs = Z.of_nat (little (bytes bs)).
Proof.
  induction bs as [|b bs ih]; [reflexivity|].
  unfold bits in ih. cbn [bits fold_right little bytes map]. now rewrite Nat2Z.inj_add,Nat2Z.inj_mul,ih.
Qed.

Lemma field_exact bs i tail : u32 bs i tail <-> field_at bs i tail.
Proof. symmetry. apply IntegerFields.exact_index. Qed.

Theorem atom_exact op bs i : atom op bs i <-> instruction op bs i.
Proof.
  split; intros encoded; destruct encoded; try solve [constructor];
    try solve [constructor; now apply field_exact].
  - apply BrTable. exists mid,last.
    split; [now apply field_exact|]. split; [now apply fields_exact|now apply field_exact].
  - eapply VarOp with (i:=i); [now apply field_exact|assumption].
  - apply Access; [|assumption]. exists mid. split; now apply field_exact.
  - destruct (IntegerFields.written _ _ _ _ H) as [len <-]. now apply Integer32.
  - destruct (IntegerFields.written _ _ _ _ H) as [len <-]. now apply Integer64.
  - rewrite bits_exact. now apply Float32.
  - rewrite bits_exact. now apply Float64.
  - apply Numeric. now apply numeric_exact.
  - destruct H as (mid & last & n & xs & d').
    apply br_table with (mid:=mid) (last:=last); [now apply field_exact|now apply fields_exact|now apply field_exact].
  - apply variable with (i:=i); [now apply field_exact|assumption].
  - destruct H as [mid [x y]]. apply access with (mid:=mid); [now apply field_exact|now apply field_exact|assumption].
  - apply i32_const. exact (IntegerFields.parsed true 32 _ H).
  - apply i64_const. exact (IntegerFields.parsed true 64 _ H).
  - rewrite <- bits_exact. now apply f32_const.
  - rewrite <- bits_exact. now apply f64_const.
  - apply number. now apply numeric_exact.
Qed.

(* The decoder checks local indices before it constructs an instruction
   tree. This early rejection never excludes a typed instruction. *)
Lemma local_bound C ps rs op bs i :
  instruction op bs i -> be_typing C [i] (Tf ps rs) ->
  local_ok (length (tc_local C)) op bs.
Proof.
  intros encoded typed. unfold local_ok. intros range.
  destruct encoded; try lia.
  - destruct (field_split _ _ _ [] H) as (n & _ & same & _). rewrite app_nil_r in same.
    rewrite same. destruct H0 as [[= <- <-]|[[= <- <-]|[[= <- <-]|[[= <- <-]|[[= <- <-]|[]]]]]]; try lia.
    + apply Get_local_typing in typed as [t [hit _]]. apply nth_error_Some. congruence.
    + apply Set_local_typing in typed as [t [hit _]]. apply nth_error_Some. congruence.
    + apply Tee_local_typing in typed as (ts & t & _ & _ & _ & hit).
      apply nth_error_Some. congruence.
  - unfold access_at,row in H0. apply in_combine_l,in_seq in H0. lia.
  - unfold numeric,row in H. apply in_combine_l,in_seq in H. lia.
Qed.

(* Block types are a single literal byte in Core 1.0. An omitted else
   arm and an explicit empty one denote the same instruction. *)
Definition type_byte t := match t with
  | T_i32 => x7f | T_i64 => x7e | T_f32 => x7d | T_f64 => x7c end.

Inductive block_type : Byte.byte -> result_type -> Prop :=
| no_result : block_type x40 []
| one_result t : block_type (type_byte t) [t].

Lemma block_encoding b rs : block_type b rs <->
  Byte.to_nat b = StackTyping.result_tag rs /\ FunctionTyping.small rs = true.
Proof.
  split.
  - intros [|[]]; now split.
  - destruct rs as [|[] [|t ts]]; intros [same small]; try discriminate;
      apply (f_equal Byte.of_nat) in same; rewrite Byte.of_to_nat in same;
      vm_compute in same; injection same as ->.
    + exact no_result.
    + exact (one_result T_i32).
    + exact (one_result T_i64).
    + exact (one_result T_f32).
    + exact (one_result T_f64).
Qed.

Definition scoped op rs body :=
  match op with
  | x03 => BI_loop (Tf [] rs) body
  | x04 => BI_if (Tf [] rs) body []
  | _ => BI_block (Tf [] rs) body
  end.

Inductive sequence : Byte.byte -> list Byte.byte -> list basic_instruction -> Prop :=
| closed delimiter : sequence delimiter [delimiter] []
| plain delimiter b raw i bs rest :
    atom (Byte.to_nat b) raw i -> sequence delimiter bs rest ->
    sequence delimiter (b :: raw ++ bs) (i::rest)
| scope delimiter b tag rs inner body tail rest :
    In b [x02;x03;x04] -> block_type tag rs ->
    sequence x0b inner body -> sequence delimiter tail rest ->
    sequence delimiter (b :: tag :: inner ++ tail) (scoped b rs body :: rest)
| choice delimiter tag rs left yes right no tail rest :
    block_type tag rs ->
    sequence x05 left yes -> sequence x0b right no -> sequence delimiter tail rest ->
    sequence delimiter (x04 :: tag :: left ++ right ++ tail) (BI_if (Tf [] rs) yes no :: rest).

Lemma split_code C i rest ps rs :
  be_typing C (i::rest) (Tf ps rs) ->
  exists ts, be_typing C [i] (Tf ps ts) /\ be_typing C rest (Tf ts rs).
Proof. apply (@be_composition_typing C [i] rest). Qed.

Lemma scoped_shape b rs body rest :
  In b [x02;x03;x04] -> FunctionTyping.small rs = true ->
  scoped b rs body :: rest =
  B.Scope (Byte.to_nat b) (StackTyping.result_tag rs) body rest.
Proof.
  intros op small. unfold B.Scope. rewrite (B.inverse _ small).
  now destruct op as [<-|[<-|[<-|[]]]].
Qed.

Lemma scoped_typed C ps ts b rs body :
  In b [x02;x03;x04] -> be_typing C [scoped b rs body] (Tf ps ts) ->
  exists inner, tc_local inner = tc_local C /\ be_typing inner body (Tf [] rs).
Proof.
  intros [<-|[<-|[<-|[]]]] typed; cbn [scoped] in typed.
  - apply Block_typing in typed as (xs & _ & _ & steps). eexists. split; [|exact steps]. reflexivity.
  - apply Loop_typing in typed as (xs & _ & _ & steps). eexists. split; [|exact steps]. reflexivity.
  - apply If_typing in typed as (xs & _ & _ & steps & _). eexists. split; [|exact steps]. reflexivity.
Qed.

Lemma valid_tag tag rs : block_type tag rs -> block_tag (Byte.to_nat tag) = true.
Proof. intros [|[]]; reflexivity. Qed.

Theorem typed_layout delimiter input code :
  sequence delimiter input code -> delimiter = x0b \/ delimiter = x05 ->
  forall C ps rs, be_typing C code (Tf ps rs) ->
    exists tree, layout (length (tc_local C)) tree (Byte.to_nat delimiter) input /\
      corresponds tree code.
Proof.
  intros encoded. induction encoded as [k|k b raw i bs rest ins more ih|
    k b tag rs inner body tail rest op kind first ih second next|
    k tag rs left yes right no tail rest kind a then_arm b else_arm c next];
    intros end_byte C ps results typed.
  - exists Done. split; [destruct end_byte as [-> | ->]; constructor|constructor].
  - destruct (split_code _ _ _ _ _ typed) as (ts & head & tail).
    destruct (ih end_byte _ _ _ tail) as [tree [valid corr]].
    apply atom_exact in ins. exists (Plain (Byte.to_nat b,raw) tree).
    split; [eapply Item; [exact ins|eapply local_bound; eassumption|assumption]|now constructor].
  - destruct (split_code _ _ _ _ _ typed) as (ts & head & after).
    destruct (scoped_typed _ _ _ _ _ _ op head) as (ctx & local & typed_body).
    destruct (ih (or_introl eq_refl) _ _ _ typed_body) as [inside [valid corr]].
    destruct (next end_byte _ _ _ after) as [tree [layout' match']].
    rewrite local in valid. exists (Scope (Byte.to_nat b) (Byte.to_nat tag) inside tree).
    assert (opens (Byte.to_nat b) = true) as opened by now destruct op as [<-|[<-|[<-|[]]]].
    split; [apply Block; [assumption|now apply valid_tag with rs|assumption|assumption]|].
    destruct (proj1 (block_encoding _ _) kind) as [-> small].
    rewrite (scoped_shape _ _ _ _ op small). apply Nested; [now apply block_op|assumption..].
  - destruct (split_code _ _ _ _ _ typed) as (ts & head & after).
    apply If_typing in head as (xs & _ & _ & yes_ok & no_ok).
    destruct (then_arm (or_intror eq_refl) _ _ _ yes_ok) as [l [valid_l corr_l]].
    destruct (else_arm (or_introl eq_refl) _ _ _ no_ok) as [r [valid_r corr_r]].
    destruct (next end_byte _ _ _ after) as [tree [layout' match']].
    exists (Choice (Byte.to_nat tag) l r tree).
    split; [apply IfElse; [now apply valid_tag with rs|exact valid_l|exact valid_r|assumption]|].
    destruct (proj1 (block_encoding _ _) kind) as [-> small].
    replace (BI_if (Tf [] rs) yes no :: rest) with (B.Choice (StackTyping.result_tag rs) yes no rest)
      by (unfold B.Choice; now rewrite (B.inverse _ small)).
    now apply Conditional.
Qed.

Lemma block_byte b : opens (Byte.to_nat b) = true -> In b [x02;x03;x04].
Proof.
  intros ok. apply block_op in ok.
  destruct ok as [eq|[eq|eq]]; apply (f_equal Byte.of_nat) in eq;
    rewrite Byte.of_to_nat in eq; vm_compute in eq; injection eq as ->; cbn [In]; auto.
Qed.

Lemma same_byte (a b : Byte.byte) : Byte.to_nat a = Byte.to_nat b -> a = b.
Proof. intros eq. apply (f_equal Byte.of_nat) in eq. now rewrite !Byte.of_to_nat in eq; inversion eq. Qed.

Theorem layout_sequence limit tree k input :
  layout limit tree k input ->
  forall code delimiter, corresponds tree code -> Byte.to_nat delimiter = k ->
    sequence delimiter input code.
Proof.
  intros stream. induction stream as [| |b raw i tree k rest head checked more ih|
    b tag inner tree k arm rest opened valid body ih more next|
    tag yes no tree k left right rest valid a then_arm b else_arm c next];
    intros code delimiter encoded end_byte; inversion encoded; subst.
  - replace delimiter with x0b by (apply same_byte; now symmetry). constructor.
  - replace delimiter with x05 by (apply same_byte; now symmetry). constructor.
  - constructor; [now apply atom_exact|eauto].
  - apply block_byte in opened.
    match goal with
    | tag_eq : StackTyping.result_tag ?rs = Byte.to_nat tag,
      small : is_true (FunctionTyping.small ?rs) |- _ =>
        rewrite <- (scoped_shape _ _ _ _ opened small);
        eapply scope; [assumption|apply block_encoding; split; [symmetry; exact tag_eq|exact small]|eauto|eauto]
    end.
  - unfold B.Choice.
    match goal with
    | tag_eq : StackTyping.result_tag ?rs = Byte.to_nat tag,
      small : is_true (FunctionTyping.small ?rs) |- _ =>
        rewrite (B.inverse _ small);
        apply choice; [apply block_encoding; split; [symmetry; exact tag_eq|exact small]|eauto|eauto|eauto]
    end.
Qed.

(* No scanner, decoder tree or local index predicate occurs on the
   right. Type checking uses the ordinary WasmCert instruction list. *)
Theorem expression_exact C args locals rs input :
  core_signatures (FunctionTyping.base C) -> FunctionTyping.small rs = true ->
  let ctx := FunctionTyping.function_context C args locals rs in
  validate_expression C args locals rs input = Some true <->
  exists code, sequence x0b input code /\ be_typing ctx code (Tf [] rs).
Proof.
  intros signatures small ctx. rewrite (expression_typing _ _ _ _ _ signatures small).
  split.
  - intros (tree & code & found & linked & typed).
    exists code. split; [eapply layout_sequence; [exact found|exact linked|reflexivity]|assumption].
  - intros (code & encoded & typed).
    destruct (typed_layout _ _ _ encoded (or_introl eq_refl) _ _ _ typed) as (tree & found & linked).
    exists tree,code. split; [exact found|now split].
Qed.

Print Assumptions expression_exact.

(* Classify each immediate by its production in §5.4. The table comes
   from the specification. It contains no opcode ranges from the decoder.
   The flat parser checks the returned width against the available bytes,
   so even a fixed-width field may run past the end here. *)
Inductive operand :=
| Reserved | Empty | BlockType | Index | LocalIndex | IndirectCall
| LabelVector | MemArg | ZeroByte | Signed32 | Signed64 | Float32Bits | Float64Bits.

Definition operand_width bs limit form : option nat :=
  match form with
  | Reserved => None
  | Empty => Some 0
  | BlockType =>
      match bs with
      | [] => None
      | t :: _ => if block_tag t then Some 1 else None
      end
  | Index => option_map (fun n => n) (width false 32 bs)
  | LocalIndex =>
      match width false 32 bs with
      | Some n => if negb (IndexDecoding.index bs <? limit) then None else Some n
      | None => None
      end
  | IndirectCall =>
      match width false 32 bs with
      | Some n => match nth_error bs n with Some 0 => Some (n + 1) | _ => None end
      | None => None
      end
  | LabelVector => table bs
  | MemArg => fields 2 bs
  | ZeroByte => match bs with 0 :: _ => Some 1 | _ => None end
  | Signed32 => width true 32 bs
  | Signed64 => width true 64 bs
  | Float32Bits => Some 4
  | Float64Bits => Some 8
  end.

Definition matches_index forms := forall bs limit,
  map (fun op => immediate op bs limit) (seq 0 256) = map (operand_width bs limit) forms.

Lemma widths forms op bs limit :
  matches_index forms -> op < 256 ->
  immediate op bs limit = operand_width bs limit (nth op forms Reserved).
Proof.
  intros all bound.
  rewrite <- map_nth, <- all.
  (* Byte 255 is reserved, so either default reduces to None. *)
  change (immediate op bs limit =
    nth op (map (fun i => immediate i bs limit) (seq 0 256)) (immediate 255 bs limit)).
  rewrite (map_nth (fun i => immediate i bs limit)), seq_nth by assumption. reflexivity.
Qed.

(* For non-structural instructions also characterize the checked prefix
   in terms of actual fields, including branch vectors and padded LEBs. *)
Theorem operand_exact forms op xs limit n :
  matches_index forms -> op < 256 -> stop op = false -> opens op = false ->
  (operand_width (bytes xs) limit (nth op forms Reserved) = Some n /\ n <= length xs <->
    exists raw tail i, xs = raw ++ tail /\ n = length raw /\ local_ok limit op raw /\ atom op raw i).
Proof.
  intros matched bound marker scope. rewrite <- (widths _ _ _ _ matched bound).
  split.
  - intros [hit room].
    destruct (immediate_cut _ _ _ _ marker scope room hit) as [ok [i code]].
    exists (firstn n xs),(skipn n xs),i. split; [now rewrite firstn_skipn|].
    split; [now rewrite firstn_length, Nat.min_l|]. split; [assumption|now apply atom_exact].
  - intros (raw & tail & i & -> & -> & ok & code).
    split; [exact (proj2 (boundary _ _ _ _ tail (proj1 (atom_exact _ _ _) code) ok))|].
    rewrite app_length. lia.
Qed.

Lemma index_exact forms ops :
  matches_index forms ->
  filter (fun op => match nth op forms Reserved with Reserved => false | _ => true end)
    (seq 0 256) = ops ->
  forall op, op < 256 ->
    (In op ops <-> exists bs limit n, immediate op bs limit = Some n /\ n <= length bs).
Proof.
  intros match_all <- op bound. rewrite filter_In.
  assert (byte : In op (seq 0 256)) by (apply in_seq; lia).
  split.
  - intros [_ present]. set (form := nth op forms Reserved) in *.
    exists (match form with BlockType => [64] | _ => repeat 0 8 end),1.
    rewrite (widths _ _ _ _ match_all bound). fold form.
    destruct form; try discriminate; (eexists; split; [reflexivity|simpl; lia]).
  - intros (bs & limit & n & ok & _). rewrite (widths _ _ _ _ match_all bound) in ok.
    split; [assumption|]. destruct (nth op forms Reserved); try discriminate; reflexivity.
Qed.
