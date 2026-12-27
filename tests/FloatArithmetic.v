(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia ZArith Reals.
From Wasm Require Import datatypes operations opsem interpreter_func.
From Proof Require Import IndexDecoding FunctionBridge BodyStream FrameSteps TruncationBits
  NumericSteps FloatSteps.
From Proof Require GlobalValues.
Import ListNotations interpreter_func.EmptyHost.
Local Open Scope bool_scope.
Local Notation word := GlobalValues.word.
Local Opaque Nat.pow.

Definition unary_ops := [UOF_ceil;UOF_floor;UOF_trunc;UOF_nearest;UOF_sqrt].
Definition binary_ops := [BOF_add;BOF_sub;BOF_mul;BOF_div;BOF_min;BOF_max].
Definition unary_base f := select f 141 155.
Definition binary_base f := select f 146 160.

Lemma unary_row f x k r :
  pair f x x -> nth_error unary_ops k = Some r ->
  FunctionBridge.numeric (unary_base f+k) (Some (BI_unop (typeof x) (Unop_f r))).
Proof.
  intros operands row. unfold FunctionBridge.numeric, FunctionBridge.row.
  eapply opcode_row with (start:=unary_base f-69) (n:=5) (i:=k)
    (xs:=map (fun p => (fst p,Some (BI_unop (typeof x) (Unop_f (snd p)))))
      (combine (seq (unary_base f) (length unary_ops)) unary_ops)).
  - inversion operands; subst; vm_compute; reflexivity.
  - rewrite nth_error_map, (numbered _ _ _ _ row). reflexivity.
Qed.

Lemma binary_row f x y k r :
  pair f x y -> nth_error binary_ops k = Some r ->
  FunctionBridge.numeric (binary_base f+k) (Some (BI_binop (typeof x) (Binop_f r))).
Proof.
  intros operands row. unfold FunctionBridge.numeric, FunctionBridge.row.
  eapply opcode_row with (start:=binary_base f-69) (n:=6) (i:=k)
    (xs:=map (fun p => (fst p,Some (BI_binop (typeof x) (Binop_f (snd p)))))
      (combine (seq (binary_base f) (length binary_ops)) binary_ops)).
  - destruct operands; vm_compute; reflexivity.
  - rewrite nth_error_map, (numbered _ _ _ _ row). reflexivity.
Qed.

(* Dispatch goes through the interpreter's actual arity and opcode
   tests. No rounding callback or arithmetic oracle is supplied. *)
Theorem unary_step f x k r stack env :
  pair f x x -> nth_error unary_ops k = Some r ->
  step (unary_base f+k,[]) (word x :: stack) env =
    Some (word (whole_value f k x) :: stack,env).
Proof.
  intros operands row. unfold step.
  rewrite (numeric_move _ _ _ _ _ _ _ (unary_row _ _ _ _ operands row)).
  assert (same : unary (unary_base f+k) (word x) = Some (word (whole_value f k x))).
  { transitivity (Some (whole f k (of_bits f (word x)))).
    - destruct f; destruct k as [|[|[|[|[|k]]]]]; try reflexivity; destruct k; discriminate.
    - unfold whole. rewrite (decode f x); [reflexivity|inversion operands; reflexivity]. }
  now rewrite same.
Qed.

Theorem binary_step f x y k r stack env :
  pair f x y -> nth_error binary_ops k = Some r ->
  step (binary_base f+k,[]) (word y :: word x :: stack) env =
    Some (word (arithmetic_value f k x y) :: stack,env).
Proof.
  intros operands row. unfold step.
  rewrite (numeric_move _ _ _ _ _ _ _ (binary_row _ _ _ _ _ operands row)).
  assert (same : binary_value (binary_base f+k) (word x) (word y) =
      Some (word (arithmetic_value f k x y))).
  { transitivity (Some (calculate_float f k (of_bits f (word x)) (of_bits f (word y)))).
    - destruct f; destruct k as [|[|[|[|[|[|k]]]]]]; try reflexivity; destruct k; discriminate.
    - unfold calculate_float. rewrite (decode f x), (decode f y) by (destruct operands; reflexivity).
      reflexivity. }
  now rewrite same.
Qed.

(* Real-valued statements require finite operands. Always retain a
   separate finiteness test: Flocq maps infinities and NaNs to real zero. *)
Definition finite v :=
  match v with
  | VAL_float32 x => Binary.is_finite _ _ x
  | VAL_float64 x => Binary.is_finite _ _ x
  | _ => false
  end.
Definition real v :=
  match v with
  | VAL_float32 x => Binary.B2R _ _ x
  | VAL_float64 x => Binary.B2R _ _ x
  | _ => 0%R
  end.

Definition round_integer mode :=
  Generic_fmt.round Zaux.radix2 (FIX.FIX_exp 0) (BinarySingleNaN.round_mode mode).
Definition round_to f :=
  let prec := match f with binary32 => 24%Z | binary64 => 53%Z end in
  let emax := match f with binary32 => 128%Z | binary64 => 1024%Z end in
  Generic_fmt.round Zaux.radix2 (SpecFloat.fexp prec emax)
    (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE).

Theorem integral f mode x :
  pair f x x -> finite x = true ->
  let v := to_whole mode f x in
  real v = round_integer mode (real x) /\
  finite v = true /\ is_sign_negative v = is_sign_negative x.
Proof.
  intros input fin. unfold to_whole. inversion input; subst; cbn [fp_unary].
  all: match goal with
    | |- context[canonical (VAL_float32 (integral32 _ ?a))] =>
        pose proof (Binary.Bnearbyint_correct 24 128 Wasm_float.FloatSize32.Hmax
          (fun _ => Wasm_float.Float32.unspec_nan_nan) mode a) as rounded
    | |- context[canonical (VAL_float64 (integral64 _ ?a))] =>
        pose proof (Binary.Bnearbyint_correct 53 1024 Wasm_float.FloatSize64.Hmax
          (fun _ => Wasm_float.Float64.unspec_nan_nan) mode a) as rounded
    end.
  all: destruct rounded as [value [classification sign]];
    cbn [finite real is_sign_negative] in fin;
    pose proof (eq_trans classification fin) as ok; unfold integral32, integral64;
    match type of ok with
    | Binary.is_finite _ _ ?y = true => destruct y
    end; try discriminate.
  all: split; [exact value|split; [reflexivity|exact (sign eq_refl)]].
Qed.

Local Transparent Floats.Float32.sqrt Floats.Float.sqrt
  Floats.Float32.add Floats.Float.add Floats.Float32.sub Floats.Float.sub
  Floats.Float32.mul Floats.Float.mul Floats.Float32.div Floats.Float.div.

(* The square root is finite for both zeros and positive finite numbers.
   Testing only the sign would exclude the negative zero. *)
Definition zero f sign :=
  match f with
  | binary32 => VAL_float32 (Binary.B754_zero 24 128 sign)
  | binary64 => VAL_float64 (Binary.B754_zero 53 1024 sign)
  end.

Theorem root f x :
  pair f x x -> finite x = true ->
  (is_sign_negative x = false \/ x = zero f true) ->
  let v := square_root f x in
  real v = round_to f (sqrt (real x)) /\
  finite v = true /\ is_sign_negative v = is_sign_negative x.
Proof.
  intros input fin domain. unfold square_root. inversion input; subst; cbn [fp_unary].
  all: unfold Floats.Float32.sqrt, Floats.Float.sqrt;
    match goal with
    | |- context[Binary.Bsqrt ?p ?e ?P ?E ?n ?m ?a] =>
        pose proof (Binary.Bsqrt_correct p e P E n m a) as rounded
    end.
  all: destruct rounded as [value [classification sign]];
    match type of classification with
    | Binary.is_finite _ _ _ = ?b => assert (ok : b = true) by
        (match type of fin with
          | finite (VAL_float32 ?x) = _ => destruct x as [| | |[]]
          | finite (VAL_float64 ?x) = _ => destruct x as [| | |[]]
          end; try reflexivity; try discriminate;
          destruct domain as [d|d]; discriminate)
    end;
    rewrite ok in classification;
    match type of classification with
    | Binary.is_finite _ _ ?y = true => destruct y
    end; try discriminate.
  all: split; [exact value|split; [reflexivity|exact (sign eq_refl)]].
Qed.

Definition infinity f sign :=
  match f with
  | binary32 => VAL_float32 (Binary.B754_infinity 24 128 sign)
  | binary64 => VAL_float64 (Binary.B754_infinity 53 1024 sign)
  end.

Definition fits f r :=
  Raux.Rlt_bool (Rabs (round_to f r))
    (Raux.bpow Zaux.radix2 (match f with binary32 => 128%Z | binary64 => 1024%Z end)).

(* Overflow produces a signed infinity. In the finite case the sign is
   observable independently of the real value, even on underflow. *)
Definition rounded_result f r sign overflow_sign v :=
  if fits f r then
    real v = round_to f r /\ finite v = true /\ is_sign_negative v = sign
  else v = infinity f overflow_sign.

Definition sum_sign r left right :=
  match Raux.Rcompare r 0%R with
  | Eq => left && right
  | Lt => true
  | Gt => false
  end.

Lemma overflow p e (v : Binary.binary_float p e) s :
  Binary.B2FF p e v = Binary.binary_overflow p e BinarySingleNaN.mode_NE s ->
  v = Binary.B754_infinity p e s.
Proof. exact (Binary.B2FF_inj p e v (Binary.B754_infinity p e s)). Qed.

Local Ltac conclude_rounding X Y result :=
  unfold rounded_result, fits, round_to;
  cbn [real finite is_sign_negative] in *;
  match type of result with
  | if ?test then _ else _ =>
    match goal with |- if _ then ?yes else ?no => change (if test then yes else no) end; destruct test
  end;
  [ destruct result as [value [classification sign]];
    match type of classification with
    | _ = ?b => let fin := fresh in
      assert (fin : b = true) by (first [reflexivity | exact X | apply Bool.andb_true_iff; split; [exact X|exact Y]]);
      try rewrite fin in classification
    end;
    match type of classification with
    | Binary.is_finite _ _ ?v = _ => destruct v
    end; try discriminate;
    (split; [exact value|split; [reflexivity|first [exact sign | exact (sign eq_refl)]]])
  | try apply proj1 in result; rewrite (overflow _ _ _ _ result); reflexivity ].

Theorem addition f x y :
  pair f x y -> finite x = true -> finite y = true ->
  let r := (real x + real y)%R in
  rounded_result f r (sum_sign r (is_sign_negative x) (is_sign_negative y))
    (is_sign_negative x) (fp_add f x y).
Proof.
  intros operands X Y. destruct operands; unfold fp_add; cbn [fp_binary];
    unfold Floats.Float32.add, Floats.Float.add;
    match goal with
    | |- context[Binary.Bplus ?p ?e ?P ?E ?n ?m ?a ?b] =>
      pose proof (Binary.Bplus_correct p e P E n m a b X Y) as result
    end; conclude_rounding X Y result.
Qed.

Theorem subtraction f x y :
  pair f x y -> finite x = true -> finite y = true ->
  let r := (real x - real y)%R in
  rounded_result f r (sum_sign r (is_sign_negative x) (negb (is_sign_negative y)))
    (is_sign_negative x) (fp_sub f x y).
Proof.
  intros operands X Y. destruct operands; unfold fp_sub; cbn [fp_binary];
    unfold Floats.Float32.sub, Floats.Float.sub;
    match goal with
    | |- context[Binary.Bminus ?p ?e ?P ?E ?n ?m ?a ?b] =>
      pose proof (Binary.Bminus_correct p e P E n m a b X Y) as result
    end; conclude_rounding X Y result.
Qed.

Theorem multiplication f x y :
  pair f x y -> finite x = true -> finite y = true ->
  let s := xorb (is_sign_negative x) (is_sign_negative y) in
  rounded_result f (real x * real y)%R s s (fp_mul f x y).
Proof.
  intros operands X Y. destruct operands; unfold fp_mul; cbn [fp_binary];
    unfold Floats.Float32.mul, Floats.Float.mul;
    match goal with
    | |- context[Binary.Bmult ?p ?e ?P ?E ?n ?m ?a ?b] =>
      pose proof (Binary.Bmult_correct p e P E n m a b) as result
    end; conclude_rounding X Y result.
Qed.

Theorem division f x y :
  pair f x y -> finite x = true -> finite y = true -> real y <> 0%R ->
  let s := xorb (is_sign_negative x) (is_sign_negative y) in
  rounded_result f (real x / real y)%R s s (fp_div f x y).
Proof.
  intros operands X Y nonzero. destruct operands; unfold fp_div; cbn [fp_binary];
    unfold Floats.Float32.div, Floats.Float.div;
    match goal with
    | |- context[Binary.Bdiv ?p ?e ?P ?E ?n ?m ?a ?b] =>
      pose proof (Binary.Bdiv_correct p e P E n m a b nonzero) as result
    end; conclude_rounding X Y result.
Qed.

Theorem zero_ties f a b :
  extreme true (zero f a) (zero f b) = zero f (a || b) /\
  extreme false (zero f a) (zero f b) = zero f (a && b).
Proof. destruct f, a, b; split; reflexivity. Qed.

Theorem negative_root_zero f :
  square_root f (zero f true) = zero f true /\
  is_nan (app_unop (Unop_f UOF_sqrt) (zero f true)) = true.
Proof. destruct f; split; reflexivity. Qed.

Theorem negative_division_zero f :
  let x := float_of_int f (-1) in
  let y := zero f false in
  fp_div f x y = infinity f true /\
  app_binop (Binop_f BOF_div) x y = Some (infinity f false).
Proof. destruct f; split; reflexivity. Qed.

Lemma finite_not_nan x : finite x = true -> is_nan x = false.
Proof. destruct x as [| |[]|[]]; try discriminate; reflexivity. Qed.

Local Transparent Floats.Float32.cmp Floats.Float.cmp
  Floats.Float32.compare Floats.Float.compare.

Lemma real_compare f x y c :
  pair f x y -> finite x = true -> finite y = true ->
  compare_bits c x y =
  Floats.cmp_of_comparison c (Some (Raux.Rcompare (real x) (real y))).
Proof.
  intros operands X Y. destruct operands; cbn [compare_bits real];
    unfold Floats.Float32.cmp, Floats.Float.cmp, Floats.Float32.compare, Floats.Float.compare;
    f_equal; apply Binary.Bcompare_correct; assumption.
Qed.

Theorem extremes f x y :
  pair f x y -> finite x = true -> finite y = true ->
  real (extreme true x y) = Rmin (real x) (real y) /\
  real (extreme false x y) = Rmax (real x) (real y).
Proof.
  intros operands X Y. unfold extreme, fp_eq, fp_lt.
  rewrite (finite_not_nan _ X), (finite_not_nan _ Y),
    (real_compare _ _ _ _ operands X Y), (real_compare _ _ _ _ operands X Y).
  destruct (Raux.Rcompare_spec (real x) (real y)) as [lt|eq|gt];
    cbn [orb cond Floats.cmp_of_comparison].
  - rewrite Rmin_left, Rmax_right by (left; assumption). now split.
  - destruct (is_sign_negative x); cbn [cond]; rewrite eq, Rmin_left, Rmax_right by apply Rle_refl; now split.
  - rewrite Rmin_right, Rmax_left by (left; assumption). now split.
Qed.

Theorem divide_by_zero f x sign :
  pair f x x -> finite x = true -> real x <> 0%R ->
  fp_div f x (zero f sign) = infinity f (xorb (is_sign_negative x) sign).
Proof.
  intros input fin nonzero. inversion input; subst.
  all: match type of fin with
       | finite (VAL_float32 ?x) = _ => destruct x
       | finite (VAL_float64 ?x) = _ => destruct x
       end; try discriminate; try (exfalso; apply nonzero; reflexivity); reflexivity.
Qed.

Lemma canonical_nan v :
  is_nan (canonical v) = true -> canonical v = positive_nan (typeof v).
Proof. unfold canonical. destruct (is_nan v) eqn:E; [reflexivity|congruence]. Qed.

Theorem unary_nan f x k :
  pair f x x -> is_nan (whole_value f k x) = true ->
  whole_value f k x = positive_nan (float_type f).
Proof.
  intros input. inversion input; subst; destruct k as [|[|[|[|k]]]];
    cbn [whole_value eqb Nat.eqb cond square_root to_whole fp_unary]; apply canonical_nan.
Qed.

Theorem binary_nan f x y k :
  pair f x y -> is_nan (arithmetic_value f k x y) = true ->
  arithmetic_value f k x y = positive_nan (float_type f).
Proof.
  intros operands. destruct k as [|[|[|[|k]]]].
  1-4: destruct operands; cbn [arithmetic_value eqb Nat.eqb cond fp_add fp_sub fp_mul fp_div fp_binary];
    apply canonical_nan.
  cbn [arithmetic_value eqb Nat.eqb cond]. unfold extreme, cond.
  destruct (is_nan x || is_nan y) eqn:e; [destruct operands; reflexivity|].
  apply Bool.orb_false_iff in e as [a b].
  destruct (fp_eq x y), (is_sign_negative x), (fp_lt x y), k; cbn [Nat.eqb eqb]; congruence.
Qed.

Print Assumptions integral.
Print Assumptions root.
Print Assumptions addition.
Print Assumptions subtraction.
Print Assumptions multiplication.
Print Assumptions division.
Print Assumptions extremes.
Print Assumptions unary_nan.
Print Assumptions binary_nan.
