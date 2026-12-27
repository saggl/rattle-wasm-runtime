(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia ZArith Logic.Eqdep_dec.
From Wasm Require Import datatypes operations opsem interpreter_func.
From Proof Require Import IndexDecoding FunctionBridge BodyStream MemoryLoads MemoryExecution
  FrameSteps TruncationBits NumericSteps.
From Proof Require GlobalValues.
Import ListNotations interpreter_func.EmptyHost.
Local Open Scope bool_scope.
Local Notation word := GlobalValues.word.
Local Opaque Nat.pow.

Inductive pair : format -> datatypes.value -> datatypes.value -> Prop :=
| single x y : pair binary32 (VAL_float32 x) (VAL_float32 y)
| double x y : pair binary64 (VAL_float64 x) (VAL_float64 y).

Lemma decode f x : typeof x = float_type f ->
  float_value (of_bits f (word x)) = x.
Proof.
  intros kind. unfold float_value, of_bits. cbn [fst snd]. rewrite <- kind. apply decode_global.
Qed.

Definition comparisons := [ROF_eq;ROF_ne;ROF_lt;ROF_gt;ROF_le;ROF_ge].
Definition comparison_base f := select f 91 97.

Lemma comparison_row f x y k r :
  pair f x y -> nth_error comparisons k = Some r ->
  FunctionBridge.numeric (comparison_base f+k) (Some (BI_relop (typeof x) (Relop_f r))).
Proof.
  intros operands row. unfold FunctionBridge.numeric, FunctionBridge.row.
  eapply opcode_row with (start:=comparison_base f-69) (n:=6) (i:=k)
    (xs:=map (fun p => (fst p,Some (BI_relop (typeof x) (Relop_f (snd p)))))
      (combine (seq (comparison_base f) (length comparisons)) comparisons)).
  - destruct operands; vm_compute; reflexivity.
  - rewrite nth_error_map, (numbered _ _ _ _ row). reflexivity.
Qed.

Lemma comparison_value f x y k r :
  pair f x y -> nth_error comparisons k = Some r ->
  compare_float k (of_bits f (word x)) (of_bits f (word y)) =
    app_relop (Relop_f r) x y.
Proof.
  intros operands row. unfold compare_float, fp_eq, fp_lt, compare_bits.
  rewrite (decode f x), (decode f y) by (destruct operands; reflexivity).
  destruct k as [|[|[|[|[|[|k]]]]]]; inversion row; subst; clear row;
    try (destruct k; discriminate); destruct operands as [a b|a b]; try reflexivity.
  - exact (eq_sym (Floats.Float32.cmp_swap Integers.Clt a b)).
  - exact (eq_sym (Floats.Float.cmp_swap Integers.Clt a b)).
  - exact (eq_sym (Floats.Float32.cmp_le_lt_eq a b)).
  - exact (eq_sym (Floats.Float.cmp_le_lt_eq a b)).
  - rewrite <- (Floats.Float32.cmp_le_lt_eq b a). exact (eq_sym (Floats.Float32.cmp_swap Integers.Cle a b)).
  - rewrite <- (Floats.Float.cmp_le_lt_eq b a). exact (eq_sym (Floats.Float.cmp_swap Integers.Cle a b)).
Qed.

Theorem compare_step ops f x y k r stack env :
  pair f x y -> nth_error comparisons k = Some r ->
  let op := comparison_base f+k in
  let i := BI_relop (typeof x) (Relop_f r) in
  let v := VAL_int32 (wasm_bool (app_relop (Relop_f r) x y)) in
  instruction op [] i /\
  step ops (op,[]) (word y :: word x :: stack) env = Some (word v :: stack,env) /\
  MemoryExecution.numeric [BI_const x;BI_const y;i] (MemoryExecution.one v).
Proof.
  intros operands row op i v. pose proof (comparison_row _ _ _ _ _ operands row) as tag.
  split; [now apply Numeric|]. split.
  - unfold step, op. rewrite (numeric_move _ _ _ _ _ _ _ tag).
    assert (value : binary_value ops (comparison_base f+k) (word x) (word y) = Some (word v)).
    { unfold v. rewrite <- truth_word, <- (comparison_value _ _ _ _ _ operands row).
      destruct operands; destruct k as [|[|[|[|[|[|k]]]]]]; try reflexivity; destruct k; discriminate. }
    now rewrite value.
  - apply compare_values; destruct operands; reflexivity.
Qed.

(* Both integer widths use the exact signed or unsigned mathematical
   value before the single nearest-even rounding in BofZ. *)
Inductive integer_input : nat -> datatypes.value -> sx -> Z -> Prop :=
| signed32 x : integer_input 0 (VAL_int32 x) SX_S (Wasm_int.Int32.signed x)
| unsigned32 x : integer_input 1 (VAL_int32 x) SX_U (Wasm_int.Int32.unsigned x)
| signed64 x : integer_input 2 (VAL_int64 x) SX_S (Wasm_int.Int64.signed x)
| unsigned64 x : integer_input 3 (VAL_int64 x) SX_U (Wasm_int.Int64.unsigned x).

Definition float_of_int f z :=
  match f with
  | binary32 => VAL_float32 (Wasm_float.Float32.BofZ z)
  | binary64 => VAL_float64 (Wasm_float.Float64.BofZ z)
  end.

Definition conversion_base f := select f 178 183.

Lemma integer_float_value ops f k x sign z :
  integer_input k x sign z ->
  NumericSteps.unary ops (conversion_base f+k) (word x) = Some (word (float_of_int f z)).
Proof.
  intros input.
  transitivity (Some (convert_float f k (word x))).
  - destruct input; destruct f; reflexivity.
  - destruct input.
    + change (Some (of_int f (signed 32 (word (VAL_int32 x)))) = Some (word (float_of_int f (Wasm_int.Int32.signed x)))).
      rewrite sign_word. destruct f; reflexivity.
    + change (Some (of_int f (Z.of_nat (Z.to_nat (Wasm_int.Int32.unsigned x)))) = Some (word (float_of_int f (Wasm_int.Int32.unsigned x)))).
      rewrite Z2Nat.id by apply Wasm_int.Int32.unsigned_range. destruct f; reflexivity.
    + change (Some (of_int f (signed 64 (word (VAL_int64 x)))) = Some (word (float_of_int f (Wasm_int.Int64.signed x)))).
      rewrite sign_word64. destruct f; reflexivity.
    + change (Some (of_int f (Z.of_nat (Z.to_nat (Wasm_int.Int64.unsigned x)))) = Some (word (float_of_int f (Wasm_int.Int64.unsigned x)))).
      rewrite Z2Nat.id by apply Wasm_int.Int64.unsigned_range. destruct f; reflexivity.
Qed.

Theorem integer_float_step ops f k x sign z stack env :
  integer_input k x sign z ->
  let op := conversion_base f+k in
  let i := BI_cvtop (float_type f) CVO_convert (typeof x) (Some sign) in
  let v := float_of_int f z in
  FunctionBridge.numeric op (Some i) /\
  step ops (op,[]) (word x :: stack) env = Some (word v :: stack,env) /\
  MemoryExecution.numeric [BI_const x;i] (MemoryExecution.one v).
Proof.
  intros input op i v.
  assert (tag : FunctionBridge.numeric op (Some i)).
  { unfold op, i, FunctionBridge.numeric, FunctionBridge.row.
    apply nth_error_In with (n:=op-69). unfold op. destruct input; destruct f; vm_compute; reflexivity. }
  split; [assumption|]. split.
  - unfold step. rewrite (numeric_move _ _ _ _ _ _ _ tag).
    unfold op. now rewrite (integer_float_value _ _ _ _ _ _ input).
  - change (MemoryExecution.numeric [BI_const x;i] (computed (Some v))).
    assert (cvt (float_type f) (Some sign) x = Some v) as same by
      (unfold v; destruct input; destruct f; reflexivity).
    rewrite <- same. unfold i. apply convert; destruct input; destruct f; reflexivity.
Qed.

(* For precision changes both engines return an exact same-format value
   or a canonical NaN. WasmCert leaves its NaN sign unspecified. *)
Inductive same_result : datatypes.value -> datatypes.value -> Prop :=
| exact_value v : same_result v v
| nan32 s : same_result (VAL_float32 (Wasm_float.Float32.canonical_nan false))
                        (VAL_float32 (Wasm_float.Float32.canonical_nan s))
| nan64 s : same_result (VAL_float64 (Wasm_float.Float64.canonical_nan false))
                        (VAL_float64 (Wasm_float.Float64.canonical_nan s)).

Local Transparent Floats.Float.to_single Floats.Float.of_single.

Lemma lt_unique (p : Lt = Lt) : p = eq_refl.
Proof. apply UIP_dec. decide equality. Qed.

Lemma demotion x :
  same_result (VAL_float32 (narrow x)) (VAL_float32 (wasm_demote x)).
Proof.
  destruct x as [s|s|s pl ok|s m e ok]; try apply exact_value.
  unfold wasm_demote. destruct (Wasm_float.Float64.is_canonical _); apply nan32.
  unfold narrow, wasm_demote, Floats.Float.to_single.
  cbn [IEEE754_extra.Bconv Wasm_float.Float64.is_canonical Wasm_float.Float64.is_nan Binary.is_nan].
  rewrite (lt_unique Wasm_float.FloatSize32.prec_gt_0), (lt_unique Wasm_float.FloatSize32.Hmax).
  apply exact_value.
Qed.

Lemma promotion x :
  same_result (VAL_float64 (widen x)) (VAL_float64 (wasm_promote x)).
Proof.
  destruct x as [s|s|s pl ok|s m e ok]; try apply exact_value.
  unfold wasm_promote. destruct (Wasm_float.Float32.is_canonical _); apply nan64.
  unfold widen, wasm_promote, Floats.Float.of_single.
  cbn [IEEE754_extra.Bconv Wasm_float.Float32.is_canonical Wasm_float.Float32.is_nan Binary.is_nan].
  rewrite (lt_unique Wasm_float.FloatSize64.prec_gt_0), (lt_unique Wasm_float.FloatSize64.Hmax).
  apply exact_value.
Qed.

Inductive precision : nat -> datatypes.value -> datatypes.value -> datatypes.value -> Prop :=
| demote x : precision 182 (VAL_float64 x) (VAL_float32 (narrow x)) (VAL_float32 (wasm_demote x))
| promote x : precision 187 (VAL_float32 x) (VAL_float64 (widen x)) (VAL_float64 (wasm_promote x)).

Lemma precision_value ops op x v w :
  precision op x v w -> NumericSteps.unary ops op (word x) = Some (word v).
Proof.
  intros conv. destruct conv.
  - change (Some (rounded binary32 (of_bits binary64 (word (VAL_float64 x)))) =
      Some (word (VAL_float32 (narrow x)))).
    unfold rounded. now rewrite (decode binary64 (VAL_float64 x) eq_refl).
  - change (Some (rounded binary64 (of_bits binary32 (word (VAL_float32 x)))) =
      Some (word (VAL_float64 (widen x)))).
    unfold rounded. now rewrite (decode binary32 (VAL_float32 x) eq_refl).
Qed.

Theorem precision_step ops op x v w stack env :
  precision op x v w ->
  let i := BI_cvtop (typeof v) CVO_convert (typeof x) None in
  FunctionBridge.numeric op (Some i) /\
  step ops (op,[]) (word x :: stack) env = Some (word v :: stack,env) /\
  same_result v w /\ MemoryExecution.numeric [BI_const x;i] (MemoryExecution.one w).
Proof.
  intros conv i.
  assert (tag : FunctionBridge.numeric op (Some i)).
  { unfold i, FunctionBridge.numeric, FunctionBridge.row.
    apply nth_error_In with (n:=op-69). destruct conv; vm_compute; reflexivity. }
  split; [assumption|]. split.
  - unfold step. rewrite (numeric_move _ _ _ _ _ _ _ tag).
    now rewrite (precision_value _ _ _ _ _ conv).
  - split; [destruct conv; [apply demotion|apply promotion]|].
    change (MemoryExecution.numeric [BI_const x;i] (computed (Some w))).
    assert (cvt (typeof v) None x = Some w) as same by (destruct conv; reflexivity).
    rewrite <- same. unfold i. apply convert; destruct conv; reflexivity.
Qed.

(* The sign sits immediately above the exponent and fraction. Its
   replacement leaves every payload bit untouched, including NaNs. *)
Definition set_sign {prec emax} s (v : Binary.binary_float prec emax) :=
  match v with
  | Binary.B754_zero _ => Binary.B754_zero _ _ s
  | Binary.B754_infinity _ => Binary.B754_infinity _ _ s
  | Binary.B754_nan _ pl ok => Binary.B754_nan _ _ s pl ok
  | Binary.B754_finite _ m e ok => Binary.B754_finite _ _ s m e ok
  end.

Local Open Scope Z_scope.
Lemma set_sign_bits mw ew (v : Binary.binary_float (mw+1) (2^(ew-1))) s :
  0 < mw -> 0 < ew ->
  Bits.bits_of_binary_float mw ew (set_sign s v) =
    Bits.bits_of_binary_float mw ew (set_sign false v) + (if s then 2^(mw+ew) else 0).
Proof.
  intros mpos epos.
  assert (weight : forall m e,
      Bits.join_bits mw ew s m e = Bits.join_bits mw ew false m e + (if s then 2^(mw+ew) else 0)).
  { intros m e. unfold Bits.join_bits. rewrite !Z.shiftl_mul_pow2, Z.pow_add_r by lia.
    destruct s; ring. }
  destruct v; cbn [set_sign Bits.bits_of_binary_float]; try apply weight.
  destruct (Zle_bool _ _); apply weight.
Qed.

Lemma sign_payload mw ew (v : Binary.binary_float (mw+1) (2^(ew-1))) :
  0 < mw -> 0 < ew ->
  let weight := 2^(mw+ew) in
  let field := Bits.bits_of_binary_float mw ew in
  Binary.Bsign _ _ v = Z.leb weight (field v) /\
  forall s, field (set_sign s v) = field v mod weight + (if s then weight else 0).
Proof.
  intros mpos epos weight field.
  pose proof (Bits.bits_of_binary_float_range _ _ mpos epos (set_sign true v)) as range.
  rewrite (set_sign_bits _ _ _ _ mpos epos), (Z.pow_add_r 2 (mw+ew) 1) in range by lia.
  fold field weight in range.
  assert (bound : 0 <= field (set_sign false v) < weight).
  { split; [apply Bits.bits_of_binary_float_range; assumption|]. change (2^1) with 2 in range. lia. }
  assert (original : field v = field (set_sign false v) + (if Binary.Bsign _ _ v then weight else 0)).
  { replace (field v) with (field (set_sign (Binary.Bsign _ _ v) v)).
    - apply set_sign_bits; assumption.
    - destruct v; reflexivity. }
  rewrite original. split.
  - destruct (Binary.Bsign _ _ v); symmetry; [apply Z.leb_le|apply Z.leb_gt]; lia.
  - intros s. rewrite (set_sign_bits _ _ _ _ mpos epos).
    fold field weight. f_equal.
    destruct (Binary.Bsign _ _ v).
    + rewrite <- (Z.mul_1_l weight) at 1. rewrite Z.mod_add by lia. now rewrite Z.mod_small.
    + now rewrite Z.add_0_r, Z.mod_small.
Qed.
Local Close Scope Z_scope.

Definition negative v :=
  match v with
  | VAL_float32 x => Binary.Bsign _ _ x
  | VAL_float64 x => Binary.Bsign _ _ x
  | _ => false
  end.
Definition replace_sign s v :=
  match v with
  | VAL_float32 x => VAL_float32 (set_sign s x)
  | VAL_float64 x => VAL_float64 (set_sign s x)
  | _ => v
  end.

Local Transparent Floats.Float32.to_bits Floats.Float.to_bits.
Lemma raw32 x : Z.of_nat (word (VAL_float32 x)) = Bits.bits_of_binary_float 23 8 x.
Proof.
  cbn [GlobalValues.word]. rewrite Z2Nat.id by apply Integers.Int.unsigned_range.
  unfold Floats.Float32.to_bits, Bits.bits_of_b32. rewrite Integers.Int.unsigned_repr_eq.
  apply Z.mod_small. exact (Bits.bits_of_binary_float_range 23 8 eq_refl eq_refl x).
Qed.
Lemma raw64 x : Z.of_nat (word (VAL_float64 x)) = Bits.bits_of_binary_float 52 11 x.
Proof.
  cbn [GlobalValues.word]. rewrite Z2Nat.id by apply Integers.Int64.unsigned_range.
  unfold Floats.Float.to_bits, Bits.bits_of_b64. rewrite Integers.Int64.unsigned_repr_eq.
  apply Z.mod_small. exact (Bits.bits_of_binary_float_range 52 11 eq_refl eq_refl x).
Qed.

Lemma sign_word f v : pair f v v ->
  negative v = leb (top f) (word v) /\
  forall s, word (replace_sign s v) = word v mod top f + (if s then top f else 0).
Proof.
  intros operands.
  assert (weight : Z.of_nat (top f) = match f with
    | binary32 => (2 ^ (23+8))%Z | binary64 => (2 ^ (52+11))%Z end).
  { unfold top. rewrite Nat2Z.inj_pow. destruct f; reflexivity. }
  split.
  - apply Bool.eq_true_iff_eq. rewrite Nat.leb_le, Nat2Z.inj_le, weight.
    inversion operands as [a b|a b]; subst; cbn [negative].
    + rewrite raw32, (proj1 (sign_payload 23 8 _ eq_refl eq_refl)). apply Z.leb_le.
    + rewrite raw64, (proj1 (sign_payload 52 11 _ eq_refl eq_refl)). apply Z.leb_le.
  - intros s. apply Nat2Z.inj. rewrite Nat2Z.inj_add, Nat2Z.inj_mod, weight.
    destruct s; try rewrite weight; inversion operands as [a b|a b]; subst; cbn [replace_sign];
      first [rewrite !raw32; apply (proj2 (sign_payload 23 8 _ eq_refl eq_refl))|
             rewrite !raw64; apply (proj2 (sign_payload 52 11 _ eq_refl eq_refl))].
Qed.

Definition sign_base f := select f 139 153.
Definition sign_op neg := if neg : bool then UOF_neg else UOF_abs.
Definition sign_result neg v := replace_sign (neg && negb (negative v)) v.

Lemma change_sign f v neg : pair f v v ->
  app_unop (Unop_f (sign_op neg)) v = sign_result neg v.
Proof.
  intros operands. inversion operands as [a b|a b]; subst;
    match goal with
    | |- context[VAL_float32 ?x] => destruct x as [[]|[]|[] pl ok|[] m e ok]
    | |- context[VAL_float64 ?x] => destruct x as [[]|[]|[] pl ok|[] m e ok]
    end; destruct neg; reflexivity.
Qed.

Lemma sign_value ops f v neg :
  pair f v v ->
  NumericSteps.unary ops (sign_base f + (if neg : bool then 1 else 0)) (word v) =
    Some (word (sign_result neg v)).
Proof.
  intros operands. unfold sign_result.
  destruct (sign_word _ _ operands) as [sign value].
  rewrite value, sign. replace (negb (leb (top f) (word v))) with (ltb (word v) (top f)).
  - destruct neg, f; reflexivity.
  - apply Bool.eq_true_iff_eq. rewrite Bool.negb_true_iff, Nat.leb_gt, Nat.ltb_lt. reflexivity.
Qed.

Theorem sign_step ops f v neg stack env :
  pair f v v ->
  let op := sign_base f + (if neg : bool then 1 else 0) in
  let i := BI_unop (typeof v) (Unop_f (sign_op neg)) in
  let result := sign_result neg v in
  FunctionBridge.numeric op (Some i) /\
  step ops (op,[]) (word v :: stack) env = Some (word result :: stack,env) /\
  MemoryExecution.numeric [BI_const v;i] (MemoryExecution.one result).
Proof.
  intros operands op i result. assert (tag : FunctionBridge.numeric op (Some i)).
  { unfold i, FunctionBridge.numeric, FunctionBridge.row. apply nth_error_In with (n:=op-69).
    unfold op. inversion operands; subst; destruct neg; vm_compute; reflexivity. }
  split; [assumption|]. split.
  - unfold step. rewrite (numeric_move _ _ _ _ _ _ _ tag).
    unfold op. now rewrite (sign_value _ _ _ _ operands).
  - unfold result, i. rewrite <- (change_sign _ _ _ operands).
    apply MemoryExecution.unary. inversion operands; subst; reflexivity.
Qed.

Definition nan v :=
  match v with
  | VAL_float32 x => Binary.is_nan _ _ x
  | VAL_float64 x => Binary.is_nan _ _ x
  | _ => false
  end.
Definition copy_code f := select f 152 166.

(* WasmCert implements a sign change here with opp, whose NaN payload
   is unspecified. The Core result below still retains all the bits. *)
Lemma copy_reference f x y :
  pair f x y -> (nan x = true -> negative x = negative y) ->
  app_binop (Binop_f BOF_copysign) x y = Some (replace_sign (negative y) x).
Proof.
  intros operands. destruct operands as [a b|a b].
  - change ((nan (VAL_float32 a) = true -> negative (VAL_float32 a) = negative (VAL_float32 b)) ->
      Some (VAL_float32 (Wasm_float.Float32.fcopysign a b)) =
      Some (replace_sign (negative (VAL_float32 b)) (VAL_float32 a))).
    unfold Wasm_float.Float32.fcopysign, Wasm_float.Float32.sign. cbn [negative].
    destruct (Binary.Bsign _ _ b); destruct a as [[]|[]|[] pl ok|[] m e ok]; intros ok_nan;
      try reflexivity; specialize (ok_nan eq_refl); discriminate.
  - change ((nan (VAL_float64 a) = true -> negative (VAL_float64 a) = negative (VAL_float64 b)) ->
      Some (VAL_float64 (Wasm_float.Float64.fcopysign a b)) =
      Some (replace_sign (negative (VAL_float64 b)) (VAL_float64 a))).
    unfold Wasm_float.Float64.fcopysign, Wasm_float.Float64.sign. cbn [negative].
    destruct (Binary.Bsign _ _ b); destruct a as [[]|[]|[] pl ok|[] m e ok]; intros ok_nan;
      try reflexivity; specialize (ok_nan eq_refl); discriminate.
Qed.

Theorem copy_step ops f x y stack env :
  pair f x y ->
  let op := copy_code f in
  let i := BI_binop (typeof x) (Binop_f BOF_copysign) in
  let v := replace_sign (negative y) x in
  FunctionBridge.numeric op (Some i) /\
  step ops (op,[]) (word y :: word x :: stack) env = Some (word v :: stack,env) /\
  ((nan x = true -> negative x = negative y) ->
    MemoryExecution.numeric [BI_const x;BI_const y;i] (MemoryExecution.one v)).
Proof.
  intros operands op i v. assert (tag : FunctionBridge.numeric op (Some i)).
  { unfold i, FunctionBridge.numeric, FunctionBridge.row. apply nth_error_In with (n:=op-69).
    unfold op. destruct operands; vm_compute; reflexivity. }
  split; [assumption|]. split.
  - unfold step. rewrite (numeric_move _ _ _ _ _ _ _ tag).
    assert (left : pair f x x) by (destruct operands; constructor).
    assert (right : pair f y y) by (destruct operands; constructor).
    unfold v, op. rewrite (proj2 (sign_word _ _ left)), (proj1 (sign_word _ _ right)).
    destruct f; reflexivity.
  - intros ok. change (MemoryExecution.numeric [BI_const x;BI_const y;i] (computed (Some v))).
    unfold v, i. rewrite <- (copy_reference _ _ _ operands ok).
    apply MemoryExecution.binary; destruct operands; reflexivity.
Qed.

Print Assumptions compare_step.
Print Assumptions integer_float_step.
Print Assumptions precision_step.
Print Assumptions sign_step.
Print Assumptions copy_step.
