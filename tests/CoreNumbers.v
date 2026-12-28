(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia ZArith.
From Wasm Require Import datatypes operations typing typing_inversion.
From Proof Require Import IndexDecoding FunctionBridge BodyStream NumericSteps.
From Proof Require FrameExecution NumericExecution IntegerSteps FloatSteps FloatArithmetic.
Import ListNotations.
Local Open Scope bool_scope.
Local Notation word := GlobalValues.word.
Local Notation words := ControlTargets.words.
Local Opaque Nat.pow GlobalValues.word step.

(* Reference rules for operators outside NumericExecution.selected.
   They depend on typed values and constructors, never the incoming
   opcode or an interpreter result. *)
Definition rounding f r v :=
  match r with
  | UOF_ceil => to_whole BinarySingleNaN.mode_UP f v
  | UOF_floor => to_whole BinarySingleNaN.mode_DN f v
  | UOF_trunc => to_whole BinarySingleNaN.mode_ZR f v
  | UOF_nearest => to_whole BinarySingleNaN.mode_NE f v
  | UOF_sqrt => square_root f v
  | _ => app_unop (Unop_f r) v
  end.

(* Test for unordered operands before comparing finite values and infinities.
   For tied zeros choose the negative zero for min, positive
   zero for max. Canonicalization handles either NaN operand. *)
Definition bound (minimum : bool) x y :=
  if (is_nan x || is_nan y) then positive_nan (typeof x)
  else if fp_eq x y then
    if Bool.eqb minimum (is_sign_negative x) then x else y
  else if Bool.eqb minimum (fp_lt x y) then x else y.

Lemma extreme_value minimum x y : extreme minimum x y = bound minimum x y.
Proof.
  unfold extreme,bound,cond. destruct minimum,(is_sign_negative x),(fp_lt x y); reflexivity.
Qed.

Definition arithmetic f r x y :=
  match r with
  | BOF_add => fp_add f x y
  | BOF_sub => fp_sub f x y
  | BOF_mul => fp_mul f x y
  | BOF_div => fp_div f x y
  | BOF_min => bound true x y
  | BOF_max => bound false x y
  | BOF_copysign => FloatSteps.replace_sign (is_sign_negative y) x
  end.

Definition trunc_signed t v :=
  let n := 8 * t_length t in
  option_map (fun z => MemoryLoads.of_word t (Z.to_nat z))
    (option_bind (Truncation.range n true) (Truncation.signed_source v)).

Local Notation shift := IntegerSteps.shift.
Definition round_op r := match r with UOF_abs | UOF_neg => false | _ => true end.
Definition enabled i :=
  match i with
  | BI_binop t (Binop_i r) => is_int_t t && shift r
  | BI_unop t (Unop_f r) => negb (is_int_t t) && round_op r
  | BI_binop t (Binop_f _) => negb (is_int_t t)
  | BI_cvtop t CVO_convert u (Some SX_S) => is_int_t t && negb (is_int_t u)
  | BI_cvtop T_f32 CVO_convert T_f64 None
  | BI_cvtop T_f64 CVO_convert T_f32 None => true
  | _ => false
  end.

Example partition :
  length StackTyping.instructions = 123 /\
  forallb (fun row => match row with
    | Some i => xorb (NumericExecution.selected i) (enabled i)
    | None => false end) StackTyping.instructions = true.
Proof. vm_compute. now split. Qed.

Definition shift_result width r x y out :=
  match out with
  | Some v => typeof v = typeof x /\
      forall i, (0 <= i < Z.of_nat width)%Z ->
        Z.testbit (Z.of_nat (word v)) i = IntegerSteps.shift_bit width r (word x) (word y) i
  | None => False
  end.

Lemma shift_exact width r x y out :
  IntegerSteps.pair width x y -> shift r = true ->
  shift_result width r x y out <->
  out = app_binop (Binop_i r) x (IntegerSteps.argument r y).
Proof.
  intros operands valid.
  assert (bits32 : forall a, Z.of_nat (word (VAL_int32 a)) = Wasm_int.Int32.unsigned a)
    by exact IntegerSteps.A32.bits_unsigned.
  assert (bits64 : forall a, Z.of_nat (word (VAL_int64 a)) = Wasm_int.Int64.unsigned a)
    by exact IntegerSteps.A64.bits_unsigned.
  assert (model : shift_result width r x y
      (app_binop (Binop_i r) x (IntegerSteps.argument r y))).
  { inversion operands as [a b|a b]; subst;
      [pose proof (IntegerSteps.A32.shift_rule r a b valid) as rule
      |pose proof (IntegerSteps.A64.shift_rule r a b valid) as rule];
      destruct r; try discriminate; try destruct s; split; try reflexivity;
      intros i range; first [rewrite bits32|rewrite bits64]; exact (rule i range). }
  split; [|intros ->; assumption].
  destruct out as [v|]; [|contradiction].
  destruct (app_binop _ _ _) as [u|]; [|contradiction].
  destruct model as [kind bits]. intros [type known].
  assert (same : forall i, (0 <= i < Z.of_nat width)%Z ->
      Z.testbit (Z.of_nat (word v)) i = Z.testbit (Z.of_nat (word u)) i)
    by (intros; rewrite known,bits by assumption; reflexivity).
  inversion operands; subst; destruct u,v; try discriminate; do 2 f_equal.
  - apply Wasm_int.Int32.same_bits_eq. now rewrite !bits32 in same.
  - apply Wasm_int.Int64.same_bits_eq. now rewrite !bits64 in same.
Qed.

Inductive calculation : basic_instruction -> list value -> option value -> Prop :=
| shifted width r x y out :
    IntegerSteps.pair width x y -> shift r = true -> shift_result width r x y out ->
    calculation (BI_binop (typeof x) (Binop_i r)) [x;y] out
| rounded f r x :
    FloatSteps.pair f x x -> round_op r = true ->
    calculation (BI_unop (typeof x) (Unop_f r)) [x] (Some (rounding f r x))
| calculated f r x y :
    FloatSteps.pair f x y ->
    calculation (BI_binop (typeof x) (Binop_f r)) [x;y] (Some (arithmetic f r x y))
| demote x :
    calculation (BI_cvtop T_f32 CVO_convert T_f64 None) [VAL_float64 x] (Some (VAL_float32 (narrow x)))
| promote x :
    calculation (BI_cvtop T_f64 CVO_convert T_f32 None) [VAL_float32 x] (Some (VAL_float64 (widen x)))
| truncate t x :
    is_int_t t = true -> is_int_t (typeof x) = false ->
    calculation (BI_cvtop t CVO_convert (typeof x) (Some SX_S)) [x] (trunc_signed t x).

(* Different derivations cannot choose different widths, precisions
   or NaN results for the same instruction and operands. *)
Lemma unique i args x y :
  calculation i args x -> calculation i args y -> x = y.
Proof.
  intros first other. destruct first; inversion other; subst; try reflexivity.
  all: repeat match goal with
    | p : FloatSteps.pair _ _ _ |- _ => inversion p; subst; clear p
    | h : shift_result _ _ _ _ _ |- _ =>
        apply shift_exact in h; [|assumption|assumption]
    end; congruence.
Qed.

Definition evaluated i vs t :=
  exists op out,
    FunctionBridge.numeric op (Some i) /\ calculation i vs out /\
    (match out with
     | None => NumericExecution.can_trap i = true
     | Some v => typeof v = t end) /\
    forall tail env, step (op,[]) (words vs ++ tail) env =
      option_map (fun v => (word v :: tail,env)) out.

Lemma shifts width r x y :
  IntegerSteps.pair width x y -> shift r = true ->
  evaluated (BI_binop (typeof x) (Binop_i r)) [x;y] (typeof x).
Proof.
  intros operands valid.
  assert (In r IntegerSteps.arithmetic_ops) as code by
    (destruct r; try discriminate; try destruct s; cbn [IntegerSteps.arithmetic_ops In]; auto 16).
  destruct (In_nth_error _ _ code) as [k index].
  exists (IntegerSteps.base width+k),(app_binop (Binop_i r) x (IntegerSteps.argument r y)).
  split; [exact (IntegerSteps.arithmetic_row _ _ _ _ _ operands index)|].
  split; [apply (shifted _ _ _ _ _ operands valid);
    now apply (proj2 (shift_exact _ _ _ _ _ operands valid))|]. split.
  - inversion operands; subst; destruct r; try discriminate; try destruct s; reflexivity.
  - intros tail env.
    destruct (IntegerSteps.arithmetic_step _ _ _ _ _ tail env operands index) as [_ [move [same _]]].
    rewrite same in move. destruct (app_binop _ _ _); exact move.
Qed.

Lemma canonical_type v : typeof (canonical v) = typeof v.
Proof. destruct v; unfold canonical; try reflexivity; destruct (is_nan _); reflexivity. Qed.

Lemma roundings f r x :
  FloatSteps.pair f x x -> round_op r = true ->
  evaluated (BI_unop (typeof x) (Unop_f r)) [x] (typeof x).
Proof.
  intros operands valid.
  assert (In r FloatArithmetic.unary_ops) as code by
    (destruct r; try discriminate; cbn [FloatArithmetic.unary_ops In]; auto 7).
  destruct (In_nth_error _ _ code) as [k index].
  exists (FloatArithmetic.unary_base f+k), (Some (rounding f r x)).
  split; [exact (FloatArithmetic.unary_row _ _ _ _ operands index)|].
  split; [exact (rounded _ _ _ operands valid)|]. split.
  - inversion operands; subst; destruct r; try discriminate;
      cbn [rounding square_root to_whole fp_unary]; now rewrite canonical_type.
  - intros tail env.
    assert (same : whole_value f k x = rounding f r x).
    { destruct k as [|[|[|[|[|k]]]]]; try (destruct k; discriminate); injection index as <-; reflexivity. }
    rewrite <- same. exact (FloatArithmetic.unary_step _ _ _ _ _ _ operands index).
Qed.

Lemma arithmetic_type f r x y :
  FloatSteps.pair f x y -> typeof (arithmetic f r x y) = typeof x.
Proof.
  intros operands. destruct operands; destruct r;
    cbn [arithmetic fp_add fp_sub fp_mul fp_div fp_binary FloatSteps.replace_sign];
    try now rewrite canonical_type.
  all: unfold bound; repeat match goal with
    | |- context [if ?c then _ else _] => destruct c
    end; reflexivity.
Qed.

Lemma float_binary f r x y :
  FloatSteps.pair f x y ->
  evaluated (BI_binop (typeof x) (Binop_f r)) [x;y] (typeof x).
Proof.
  intros operands.
  assert (r = BOF_copysign \/ r <> BOF_copysign) as cases by (destruct r; auto; right; discriminate).
  destruct cases as [->|other].
  - exists (FloatSteps.copy_code f),(Some (arithmetic f BOF_copysign x y)).
    split; [exact (proj1 (FloatSteps.copy_step _ _ _ [] (fun _ => 0) operands))|].
    split; [exact (calculated _ _ _ _ operands)|]. split; [now apply arithmetic_type|].
    intros tail env. exact (proj1 (proj2 (FloatSteps.copy_step _ _ _ tail env operands))).
  - assert (In r FloatArithmetic.binary_ops) as code by
      (destruct r; try contradiction; cbn [FloatArithmetic.binary_ops In]; auto 8).
    destruct (In_nth_error _ _ code) as [k index].
    exists (FloatArithmetic.binary_base f+k),(Some (arithmetic f r x y)).
    split; [exact (FloatArithmetic.binary_row _ _ _ _ _ operands index)|].
    split; [exact (calculated _ _ _ _ operands)|]. split; [now apply arithmetic_type|].
    intros tail env.
    assert (same : arithmetic_value f k x y = arithmetic f r x y).
    { destruct k as [|[|[|[|[|[|k]]]]]]; try (destruct k; discriminate);
        injection index as <-; first [reflexivity|apply extreme_value]. }
    rewrite <- same. exact (FloatArithmetic.binary_step _ _ _ _ _ _ _ operands index).
Qed.

Lemma precision op x v w :
  FloatSteps.precision op x v w ->
  evaluated (BI_cvtop (typeof v) CVO_convert (typeof x) None) [x] (typeof v).
Proof.
  intros conversion. exists op,(Some v).
  split; [exact (proj1 (FloatSteps.precision_step _ _ _ _ [] (fun _ => 0) conversion))|].
  split; [destruct conversion; constructor|]. split; [reflexivity|].
  intros tail env. exact (proj1 (proj2 (FloatSteps.precision_step _ _ _ _ tail env conversion))).
Qed.

Lemma signed_word t v n :
  option_bind (Truncation.range (8 * t_length t) true) (Truncation.signed_source v) =
    Some (Z.of_nat n) ->
  word (MemoryLoads.of_word t n) = n.
Proof.
  intros hit. rewrite MemoryLoads.word_bits. apply Nat.mod_small.
  destruct (Truncation.signed_source v) as [z|] eqn:source; [|discriminate].
  cbn [option_bind] in hit. unfold Truncation.range in hit.
  destruct (_ && _) eqn:ok; [|discriminate]. injection hit as bits.
  apply Nat2Z.inj_lt. rewrite Nat2Z.inj_pow, <- bits. apply Z.mod_pos_bound.
  apply Z.pow_pos_nonneg; lia.
Qed.

Lemma truncations op x :
  T.is_trunc op -> T.signed op = true -> typeof x = T.input_type op ->
  evaluated (T.opcode op) [x] (T.output_type op).
Proof.
  intros valid signed kind.
  assert (integer : is_int_t (T.output_type op) = true).
  { unfold T.output_type. now destruct (Truncation.target op =? 32). }
  assert (float : is_int_t (typeof x) = false).
  { rewrite kind. unfold T.input_type. now destruct (T.source op). }
  assert (size : Truncation.target op = 8 * t_length (T.output_type op)).
  { unfold T.output_type. destruct (T.width op) as [->| ->]; reflexivity. }
  exists op,(trunc_signed (T.output_type op) x).
  split; [now apply T.numeric_row|]. split.
  - unfold T.opcode,T.extension. rewrite signed, <- kind. now constructor.
  - pose proof (T.raw_range _ _ kind) as reference.
    rewrite signed,size in reference. unfold trunc_signed. rewrite <- reference.
    destruct (T.trunc_raw op (word x)) as [n|] eqn:raw.
    + cbn [option_map]. rewrite Nat2Z.id. split.
      * destruct (T.output_type op); reflexivity.
      * intros tail env. change (words [x] ++ tail) with (word x :: tail).
        rewrite (proj1 (truncation _ _ tail env valid kind)),raw.
        rewrite (signed_word _ _ _ (eq_sym reference)). reflexivity.
    + split.
      * unfold T.opcode,T.extension. rewrite signed. unfold T.input_type. now destruct (T.source op).
      * intros tail env. change (words [x] ++ tail) with (word x :: tail).
        now rewrite (proj1 (truncation _ _ tail env valid kind)),raw.
Qed.

Lemma unary t r x :
  enabled (BI_unop t r) = true -> typeof x = t ->
  evaluated (BI_unop t r) [x] t.
Proof.
  intros ok <-. destruct r; [discriminate|].
  destruct x; try discriminate;
    [apply (roundings T.binary32)|apply (roundings T.binary64)]; first [constructor|exact ok].
Qed.

Lemma binary t r x y :
  enabled (BI_binop t r) = true -> typeof x = t -> typeof y = t ->
  evaluated (BI_binop t r) [x;y] t.
Proof.
  intros ok <- other. destruct r; destruct x,y; try discriminate.
  - apply (shifts 32); [constructor|exact ok].
  - apply (shifts 64); [constructor|exact ok].
  - apply (float_binary T.binary32); constructor.
  - apply (float_binary T.binary64); constructor.
Qed.

Lemma conversion t u c sign x :
  enabled (BI_cvtop t c u sign) = true -> typeof x = u ->
  evaluated (BI_cvtop t c u sign) [x] t.
Proof.
  intros ok <-. destruct c,sign as [[]|]; destruct t,x; try discriminate.
  - apply (truncations 168); [unfold T.is_trunc; lia|reflexivity|reflexivity].
  - apply (truncations 170); [unfold T.is_trunc; lia|reflexivity|reflexivity].
  - apply (truncations 174); [unfold T.is_trunc; lia|reflexivity|reflexivity].
  - apply (truncations 176); [unfold T.is_trunc; lia|reflexivity|reflexivity].
  - exact (precision _ _ _ _ (FloatSteps.demote _)).
  - exact (precision _ _ _ _ (FloatSteps.promote _)).
Qed.

Lemma typed C i vs ts :
  be_typing C [i] (Tf (map typeof vs) ts) -> enabled i = true ->
  exists below args t, vs = below ++ args /\ ts = map typeof below ++ [t] /\ evaluated i args t.
Proof.
  intros legal valid. destruct i; try discriminate.
  - destruct (Unop_typing legal) as [<- [ps input]].
    destruct (FrameExecution.split_types _ _ _ input) as
      (below & [|x [|y ys]] & -> & <- & types); try discriminate.
    injection types as ty. exists below,[x],(typeof x). rewrite map_app.
    split; [reflexivity|]. split; [reflexivity|].
    rewrite ty. now apply unary.
  - destruct (Binop_typing legal) as [input [ps ->]].
    rewrite <- seq.catA in input.
    destruct (FrameExecution.split_types _ _ _ input) as
      (below & [|x [|y [|z ys]]] & -> & <- & types); try discriminate.
    injection types as tx ty. do 3 eexists. split; [reflexivity|]. split; [reflexivity|].
    now apply binary.
  - destruct (Cvtop_typing legal) as (ps & input & -> & _).
    destruct (FrameExecution.split_types _ _ _ input) as
      (below & [|x [|y ys]] & -> & <- & types); try discriminate.
    injection types as tx. do 3 eexists. split; [reflexivity|]. split; [reflexivity|].
    now apply conversion.
Qed.

(* A single stack and local environment suffice to recover the
   typed result. Equality of raw words includes every NaN payload. *)
Theorem execute C op bs i vs ts :
  FunctionBridge.instruction op bs i -> enabled i = true ->
  be_typing C [i] (Tf (map typeof vs) ts) ->
  FunctionBridge.numeric op (Some i) /\
  exists below args t, vs = below ++ args /\ ts = map typeof below ++ [t] /\
    (exists out, calculation i args out) /\
    forall out tail env, calculation i args out <->
      (match out with None => NumericExecution.can_trap i = true | Some v => typeof v = t end) /\
      step (op,bytes bs) (words args ++ tail) env =
        option_map (fun v => (word v :: tail,env)) out.
Proof.
  intros ins valid legal.
  assert (kind : NumericExecution.numeric_kind i = true) by (destruct i; try discriminate; reflexivity).
  destruct (NumericExecution.numeric_instruction _ _ _ ins kind) as [actual ->].
  destruct (typed _ _ _ _ legal valid) as
    (below & args & t & input & output & n & out & row & reference & types & move).
  assert (op = n) by (rewrite (NumericExecution.number _ _ actual), (NumericExecution.number _ _ row); reflexivity).
  subst n. split; [assumption|]. exists below,args,t.
  split; [assumption|]. split; [assumption|]. split; [now exists out|].
  intros other tail env. split.
  - intros rule. rewrite (unique _ _ _ _ rule reference). split; [exact types|apply move].
  - intros [ty result]. change (bytes []) with (@nil nat) in result.
    rewrite move in result.
    assert (out = other); [|congruence].
    destruct out as [v|],other as [u|]; try discriminate; [|reflexivity].
    injection result as bits.
    rewrite <- (MemoryExecution.decode_global v), <- (MemoryExecution.decode_global u).
    now rewrite types,ty,bits.
Qed.

Print Assumptions execute.
