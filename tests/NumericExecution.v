(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia ZArith.
From Wasm Require Import datatypes datatypes_properties operations typing.
From Proof Require Import IndexDecoding FunctionBridge BodyStream NumericSteps.
From Proof Require IntegerSteps FloatSteps.
Import ListNotations.
Local Open Scope bool_scope.
Local Notation word := GlobalValues.word.
Local Notation words := ControlTargets.words.
Local Opaque Nat.pow GlobalValues.word step.

(* The reverse lookup checks the whole opcode table once. It lets us use
   a value lemma proved for an opcode interval on the actual fetched bytes. *)
Definition same_operator i j :=
  match i, j with
  | Some (BI_testop t _), Some (BI_testop u _) => value_type_beq t u
  | Some (BI_unop t (Unop_i a)), Some (BI_unop u (Unop_i b)) => value_type_beq t u && unop_i_beq a b
  | Some (BI_unop t (Unop_f a)), Some (BI_unop u (Unop_f b)) => value_type_beq t u && unop_f_beq a b
  | Some (BI_binop t (Binop_i a)), Some (BI_binop u (Binop_i b)) => value_type_beq t u && binop_i_beq a b
  | Some (BI_binop t (Binop_f a)), Some (BI_binop u (Binop_f b)) => value_type_beq t u && binop_f_beq a b
  | Some (BI_relop t (Relop_i a)), Some (BI_relop u (Relop_i b)) => value_type_beq t u && relop_i_beq a b
  | Some (BI_relop t (Relop_f a)), Some (BI_relop u (Relop_f b)) => value_type_beq t u && relop_f_beq a b
  | Some (BI_cvtop t c s e), Some (BI_cvtop u d v f) =>
      value_type_beq t u && cvtop_beq c d && value_type_beq s v &&
      match e, f with Some x, Some y => sx_beq x y | None, None => true | _,_ => false end
  | _,_ => false
  end.
Definition lookup (instructions : list (option basic_instruction)) i :=
  69 + seq.find (same_operator i) instructions.
Definition opcode := lookup StackTyping.instructions.
Definition inverse (xs : list (option basic_instruction)) :=
  forallb (fun p => fst p =? lookup xs (snd p)) (combine (seq 69 123) xs).

Lemma number op i : FunctionBridge.numeric op i -> op = opcode i.
Proof.
  assert (table : inverse StackTyping.instructions = true) by (vm_compute; reflexivity).
  unfold inverse in table.
  intros row. apply forallb_forall with (x:=(op,i)) in table; [now apply Nat.eqb_eq|exact row].
Qed.

Definition numeric_kind i :=
  match i with
  | BI_unop _ _ | BI_binop _ _ | BI_relop _ _ | BI_testop _ _ | BI_cvtop _ _ _ _ => true
  | _ => false
  end.

Lemma numeric_instruction op bs i : instruction op bs i -> numeric_kind i = true ->
  FunctionBridge.numeric op (Some i) /\ bs = [].
Proof.
  intros ins. destruct ins; try discriminate; try (now split).
  - match goal with r : row _ _ _ _ |- _ =>
      cbn [row seq combine In] in r;
      destruct r as [e|[e|[e|[e|[e|[]]]]]]; inversion e; subst; discriminate
    end.
  - match goal with r : access_at _ _ |- _ =>
      pose proof (in_combine_r _ _ _ _ r) as possible;
      cbn [StackTyping.accesses In] in possible;
      repeat destruct possible as [<-|possible]; first [discriminate|contradiction]
    end.
Qed.

Definition computes i vs v :=
  exists op, FunctionBridge.numeric op (Some i) /\
    (forall stack env, step (op,[]) (words vs ++ stack) env = Some (word v :: stack,env)) /\
    MemoryExecution.numeric (map BI_const vs ++ [i]) (MemoryExecution.one v).

Lemma computed_row op i vs v :
  FunctionBridge.numeric op (Some i) ->
  (forall stack env,
    step (op,[]) (words vs ++ stack) env = Some (word v :: stack,env) /\
    MemoryExecution.numeric (map BI_const vs ++ [i]) (MemoryExecution.one v)) ->
  computes i vs v.
Proof.
  intros row both. exists op. split; [assumption|]. split.
  - intros. apply both.
  - exact (proj2 (both [] (fun _ => 0))).
Qed.

Lemma comparison base width x y r :
  integer_pair base width x y ->
  computes (BI_relop (typeof x) (Relop_i r)) [x;y]
    (VAL_int32 (wasm_bool (app_relop (Relop_i r) x y))).
Proof.
  intros operands. assert (In r int_relations) as code.
  { destruct r; try destruct s; cbn [int_relations In]; auto 12. }
  destruct (In_nth_error _ _ code) as [k index].
  apply (computed_row (base+k)); [exact (relation_tag _ _ _ _ _ _ operands index)|].
  intros stack env. exact (proj2 (compare_step _ _ _ _ _ _ stack env operands index)).
Qed.

Lemma float_comparison f x y r :
  FloatSteps.pair f x y ->
  computes (BI_relop (typeof x) (Relop_f r)) [x;y]
    (VAL_int32 (wasm_bool (app_relop (Relop_f r) x y))).
Proof.
  intros operands. assert (In r FloatSteps.comparisons) as code.
  { destruct r; cbn [FloatSteps.comparisons In]; auto 8. }
  destruct (In_nth_error _ _ code) as [k index].
  apply (computed_row (FloatSteps.comparison_base f+k)).
  - exact (FloatSteps.comparison_row _ _ _ _ _ operands index).
  - intros stack env. exact (proj2 (FloatSteps.compare_step _ _ _ _ _ stack env operands index)).
Qed.

Lemma bit_count width x r : IntegerSteps.pair width x x ->
  computes (BI_unop (typeof x) (Unop_i r)) [x] (app_unop (Unop_i r) x).
Proof.
  intros operands. assert (In r IntegerSteps.count_ops) as code by
    (destruct r; cbn [IntegerSteps.count_ops In]; auto).
  destruct (In_nth_error _ _ code) as [k index].
  apply (computed_row (IntegerSteps.count_base width+k)).
  - exact (IntegerSteps.count_row _ _ _ _ operands index).
  - intros stack env. exact (proj2 (IntegerSteps.count_step _ _ _ _ stack env operands index)).
Qed.

Lemma float_sign f x neg : FloatSteps.pair f x x ->
  computes (BI_unop (typeof x) (Unop_f (FloatSteps.sign_op neg))) [x]
    (app_unop (Unop_f (FloatSteps.sign_op neg)) x).
Proof.
  intros operands. rewrite (FloatSteps.change_sign _ _ _ operands).
  apply (computed_row (FloatSteps.sign_base f + (if neg then 1 else 0))).
  - exact (proj1 (FloatSteps.sign_step _ _ neg [] (fun _ => 0) operands)).
  - intros stack env. exact (proj2 (FloatSteps.sign_step _ _ neg stack env operands)).
Qed.

Lemma zero base width x : integer_pair base width x x ->
  computes (BI_testop (typeof x) TO_eqz) [x] (VAL_int32 (wasm_bool (eqb (word x) 0))).
Proof.
  intros operands. apply (computed_row (base-1)).
  - pose proof (proj1 (zero_test _ _ _ [] (fun _ => 0) operands)) as ins.
    exact (proj1 (numeric_instruction _ _ _ ins eq_refl)).
  - intros stack env. exact (proj2 (zero_test _ _ _ stack env operands)).
Qed.

Definition total i ps t :=
  forall vs, map typeof vs = ps -> exists v, typeof v = t /\ computes i vs v.

Theorem compare_total t r :
  relop_type_agree t r -> total (BI_relop t r) [t;t] T_i32.
Proof.
  intros legal [|x [|y [|extra vs]]] typed; try discriminate.
  injection typed as a b. exists (VAL_int32 (wasm_bool (app_relop r x y))). split; [reflexivity|].
  destruct legal; rewrite <- a; destruct x,y; try discriminate.
  - apply (comparison 70 32). constructor.
  - apply (comparison 81 64). constructor.
  - apply (float_comparison T.binary32). constructor.
  - apply (float_comparison T.binary64). constructor.
Qed.

Theorem test_total t r :
  is_int_t t = true -> total (BI_testop t r) [t] T_i32.
Proof.
  intros legal [|x [|extra vs]] typed; try discriminate.
  injection typed as <-. destruct r.
  exists (VAL_int32 (wasm_bool (eqb (word x) 0))). split; [reflexivity|].
  destruct x; try discriminate; [apply (zero 70 32)|apply (zero 81 64)]; constructor.
Qed.

Definition unary_ok op :=
  match op with
  | Unop_i _ | Unop_f UOF_neg | Unop_f UOF_abs => true
  | _ => false
  end.

Theorem unary_total t r :
  unop_type_agree t r -> unary_ok r = true -> total (BI_unop t r) [t] t.
Proof.
  intros legal enabled [|x [|extra vs]] typed; try discriminate.
  injection typed as ty. exists (app_unop r x).
  destruct legal; rewrite <- ty; destruct x; try discriminate; split; try reflexivity.
  - apply (bit_count 32). constructor.
  - apply (bit_count 64). constructor.
  - destruct op; try discriminate;
      [apply (float_sign T.binary32 _ true)|apply (float_sign T.binary32 _ false)]; constructor.
  - destruct op; try discriminate;
      [apply (float_sign T.binary64 _ true)|apply (float_sign T.binary64 _ false)]; constructor.
Qed.

(* These integer binary operations are total and agree on every operand
   with the pinned reference, without adjusting shift counts. *)
Definition binary_ok op :=
  match op with
  | Binop_i r => match r with
    | BOI_div _ | BOI_rem _ | BOI_shl | BOI_shr _ => false
    | _ => true
    end
  | Binop_f _ => false
  end.

Lemma binary_value width x y r :
  IntegerSteps.pair width x y -> binary_ok (Binop_i r) = true ->
  exists v, typeof v = typeof x /\ computes (BI_binop (typeof x) (Binop_i r)) [x;y] v.
Proof.
  intros operands valid.
  assert (In r IntegerSteps.arithmetic_ops) as code by
    (destruct r; try discriminate; cbn [IntegerSteps.arithmetic_ops In]; auto 17).
  destruct (In_nth_error _ _ code) as [k index].
  assert (compatible : IntegerSteps.compatible width r y) by (destruct r; try discriminate; exact I).
  assert (exists v, app_binop (Binop_i r) x y = Some v /\ typeof v = typeof x) as result.
  { unfold IntegerSteps.pair in operands. inversion operands; subst;
      destruct r; try discriminate; eexists; split; reflexivity. }
  destruct result as (v & value & kind). exists v. split; [assumption|].
  apply (computed_row (IntegerSteps.base width+k)).
  - exact (IntegerSteps.arithmetic_row _ _ _ _ _ operands index).
  - intros stack env.
    destruct (IntegerSteps.arithmetic_step _ _ _ _ _ stack env operands index)
      as [_ [move [_ reference]]].
    destruct (reference compatible) as [bits reduction].
    rewrite value in bits, reduction. rewrite bits in move. now split.
Qed.

Theorem binary_total t r :
  binop_type_agree t r -> binary_ok r = true -> total (BI_binop t r) [t;t] t.
Proof.
  intros legal valid [|x [|y [|extra vs]]] typed; try discriminate.
  injection typed as a b. destruct legal; try discriminate; rewrite <- a;
    destruct x,y; try discriminate.
  - apply (binary_value 32); [constructor|assumption].
  - apply (binary_value 64); [constructor|assumption].
Qed.

Lemma change_bits op x t : same_bits op (typeof x) t ->
  computes (BI_cvtop t CVO_reinterpret (typeof x) None) [x] (wasm_deserialise (bits x) t).
Proof.
  intros same. apply (computed_row op).
  - pose proof (proj1 (reinterpret_bits _ _ _ [] (fun _ => 0) same)) as row.
    exact (proj1 (numeric_instruction _ _ _ row eq_refl)).
  - intros stack env.
    destruct (reinterpret_bits _ _ _ stack env same) as [_ [move [_ agrees]]]. now split.
Qed.

Theorem reinterpret_total t u :
  t <> u -> Nat.eqb (t_length t) (t_length u) = true ->
  total (BI_cvtop t CVO_reinterpret u None) [u] t.
Proof.
  intros diff size [|x [|extra vs]] typed; try discriminate.
  injection typed as <-. exists (wasm_deserialise (bits x) t). split.
  - destruct t; reflexivity.
  - destruct t,x; try discriminate; try (exfalso; apply diff; reflexivity);
      eapply change_bits; constructor.
Qed.

Lemma integer_cast op x v ext : int_conversion op x v ext ->
  computes (BI_cvtop (typeof v) CVO_convert (typeof x) ext) [x] v.
Proof.
  intros conv. apply (computed_row op).
  - pose proof (proj1 (cast _ _ _ _ [] (fun _ => 0) conv)) as row.
    exact (proj1 (numeric_instruction _ _ _ row eq_refl)).
  - intros stack env. exact (proj2 (cast _ _ _ _ stack env conv)).
Qed.

Lemma from_int f k x sign z :
  FloatSteps.integer_input k x sign z ->
  computes (BI_cvtop (float_type f) CVO_convert (typeof x) (Some sign)) [x] (FloatSteps.float_of_int f z).
Proof.
  intros arg. apply (computed_row (FloatSteps.conversion_base f+k)).
  - exact (proj1 (FloatSteps.integer_float_step f _ _ _ _ [] (fun _ => 0) arg)).
  - intros stack env. exact (proj2 (FloatSteps.integer_float_step f _ _ _ _ stack env arg)).
Qed.

(* convert_helper also lists reinterpretations. Actual numeric conversion
   from an integer always supplies a signedness. *)
Theorem conversion_total t u sign :
  convert_helper (Some sign) t u = true -> is_int_t u = true ->
  total (BI_cvtop t CVO_convert u (Some sign)) [u] t.
Proof.
  intros legal enabled [|x [|extra vs]] typed; try discriminate.
  injection typed as <-.
  destruct x as [i|i| |]; try discriminate; destruct t, sign; try discriminate.
  all: first
    [ exists (VAL_int64 (wasm_extend_s i)); split; [reflexivity|exact (integer_cast _ _ _ _ (extend_signed i))]
    | exists (VAL_int64 (wasm_extend_u i)); split; [reflexivity|exact (integer_cast _ _ _ _ (extend_unsigned i))]
    | exists (VAL_int32 (wasm_wrap i)); split; [reflexivity|exact (integer_cast _ _ _ _ (wrap i))]
    | (eexists; split; [|eapply (from_int T.binary32); constructor]); reflexivity
    | (eexists; split; [|eapply (from_int T.binary64); constructor]); reflexivity ].
Qed.

(* These are the only instructions that can interrupt a typed segment
   of local and numeric operations. *)
Definition division r :=
  match r with Binop_i (BOI_div _ | BOI_rem _) => true | _ => false end.

Definition can_trap i :=
  match i with
  | BI_unreachable => true
  | BI_binop _ r => division r
  | BI_cvtop _ CVO_convert u (Some _) => negb (is_int_t u)
  | _ => false
  end.

Definition checked i ps t :=
  forall vs, map typeof vs = ps ->
  (exists v, typeof v = t /\ computes i vs v) \/
  (can_trap i = true /\ exists op, FunctionBridge.numeric op (Some i) /\
    (forall stack env, step (op,[]) (words vs ++ stack) env = None) /\
    MemoryExecution.numeric (map BI_const vs ++ [i]) None).

Lemma always i ps t : total i ps t -> checked i ps t.
Proof. intros success vs typed. left. now apply success. Qed.

Definition row_result i vs t :=
  exists op out, FunctionBridge.numeric op (Some i) /\
    (forall v, out = Some v -> typeof v = t) /\
    (forall stack env, step (op,[]) (words vs ++ stack) env =
      option_map (fun v => (word v :: stack,env)) out) /\
    MemoryExecution.numeric (map BI_const vs ++ [i]) (MemoryExecution.computed out).

Lemma checked_row i ps t :
  can_trap i = true ->
  (forall vs, map typeof vs = ps -> row_result i vs t) ->
  checked i ps t.
Proof.
  intros may spec vs typed.
  destruct (spec vs typed) as (op & [v|] & row & kind & move & reduction).
  - left. exists v. split; [now apply kind|]. exists op. auto.
  - right. split; [exact may|]. exists op. auto.
Qed.

Lemma divide width x y r : IntegerSteps.pair width x y ->
  division (Binop_i r) = true ->
  row_result (BI_binop (typeof x) (Binop_i r)) [x;y] (typeof x).
Proof.
  intros operands valid.
  assert (In r IntegerSteps.arithmetic_ops) as code by
    (destruct r; try discriminate; destruct s; cbn [IntegerSteps.arithmetic_ops In]; auto 10).
  destruct (In_nth_error _ _ code) as [k index].
  assert (compatible : IntegerSteps.compatible width r y) by (destruct r; try discriminate; exact I).
  exists (IntegerSteps.base width+k),(app_binop (Binop_i r) x y).
  split; [exact (IntegerSteps.arithmetic_row _ _ _ _ _ operands index)|]. split.
  - intros v hit. inversion operands; subst; cbn [app_binop] in hit;
      destruct (app_binop_i _ _ _) in hit; inversion hit; reflexivity.
  - split.
    + intros stack env. destruct (IntegerSteps.arithmetic_step _ _ _ _ _ stack env operands index)
        as [_ [move [_ reference]]].
      rewrite (proj1 (reference compatible)) in move.
      destruct (app_binop (Binop_i r) x y); exact move.
    + apply MemoryExecution.binary; inversion operands; subst; reflexivity.
Qed.

Theorem binary_checked t r :
  binop_type_agree t r -> (binary_ok r || division r) = true ->
  checked (BI_binop t r) [t;t] t.
Proof.
  intros legal valid. apply Bool.orb_true_iff in valid as [ok|div].
  - apply always. now apply binary_total.
  - apply checked_row; [exact div|].
    intros [|x [|y [|extra vs]]] typed; try discriminate.
    injection typed as a b. destruct legal; try discriminate; rewrite <- a;
      destruct x,y; try discriminate.
    + apply (divide 32); [constructor|assumption].
    + apply (divide 64); [constructor|assumption].
Qed.

Lemma unsigned_trunc op :
  T.is_trunc op -> T.extension op = Some SX_U ->
  checked (T.opcode op) [T.input_type op] (T.output_type op).
Proof.
  intros valid unsigned. apply checked_row.
  { unfold T.opcode. rewrite unsigned. unfold T.input_type. destruct (T.source op); reflexivity. }
  intros [|x [|y vs]] typed; try discriminate. injection typed as ty.
  assert (ok : Truncation.compatible (T.output_type op) (T.extension op) x)
    by (rewrite unsigned; destruct (T.output_type op); exact I).
  set (out := cvt (T.output_type op) (T.extension op) x).
  exists op,out. split; [now apply T.numeric_row|]. split.
  - intros v hit. unfold out,cvt in hit. destruct (T.output_type op);
      match type of hit with option_map _ ?a = _ => destruct a end;
      inversion hit; reflexivity.
  - split.
    + intros stack env. change (words [x] ++ stack) with (word x :: stack).
      rewrite (proj1 (truncation _ _ stack env valid ty)).
      pose proof (T.reference_result _ _ ty ok) as same. fold out in same.
      destruct out as [v|] eqn:result, (T.trunc_raw op (word x)) as [n|]; try discriminate; try reflexivity.
      * destruct v; try discriminate; injection same as bits;
          apply (f_equal Z.to_nat) in bits; rewrite Nat2Z.id in bits; rewrite <- bits; reflexivity.
      * unfold out,cvt,T.output_type in result. destruct (Nat.eqb (Truncation.target op) 32);
          match type of result with option_map _ ?a = _ => destruct a end;
          inversion result; subst; discriminate.
    + unfold out. rewrite (T.decode_result _ _ ty ok). exact (proj2 (T.truncation_step op x valid ty ok)).
Qed.

Definition conversion_ok u sign :=
  match sign with SX_S => is_int_t u | SX_U => true end.

Theorem conversion_checked t u sign :
  convert_helper (Some sign) t u = true -> conversion_ok u sign = true ->
  checked (BI_cvtop t CVO_convert u (Some sign)) [u] t.
Proof.
  intros legal valid. destruct (is_int_t u) eqn:integer.
  - apply always. now apply conversion_total.
  - destruct sign; [unfold conversion_ok in valid; congruence|]. destruct t,u; try discriminate.
    + apply (unsigned_trunc 169); [unfold T.is_trunc; lia|reflexivity].
    + apply (unsigned_trunc 171); [unfold T.is_trunc; lia|reflexivity].
    + apply (unsigned_trunc 175); [unfold T.is_trunc; lia|reflexivity].
    + apply (unsigned_trunc 177); [unfold T.is_trunc; lia|reflexivity].
Qed.

Definition selected i :=
  match i with
  | BI_testop _ _ | BI_relop _ _ | BI_cvtop _ CVO_reinterpret _ None => true
  | BI_cvtop _ CVO_convert u (Some s) => conversion_ok u s
  | BI_unop _ r => unary_ok r
  | BI_binop _ r => binary_ok r || division r
  | _ => false
  end.

Example selected_rows :
  length (filter (fun row => match row with Some i => selected i | None => false end)
    StackTyping.instructions) = 87.
Proof. vm_compute. reflexivity. Qed.

Theorem execute op bs i ps t vs :
  instruction op bs i -> numeric_kind i = true -> checked i ps t -> map typeof vs = ps ->
  FunctionBridge.numeric op (Some i) /\
  ((exists v, typeof v = t /\
    (forall stack env, step (op,bytes bs) (words vs ++ stack) env = Some (word v :: stack,env)) /\
    MemoryExecution.numeric (map BI_const vs ++ [i]) (MemoryExecution.one v)) \/
   (can_trap i = true /\
    (forall stack env, step (op,bytes bs) (words vs ++ stack) env = None) /\
    MemoryExecution.numeric (map BI_const vs ++ [i]) None)).
Proof.
  intros ins kind supported types.
  destruct (numeric_instruction _ _ _ ins kind) as [actual ->].
  split; [exact actual|]. destruct (supported vs types)
    as [(v & ty & n & row & step & reduction)|(may & n & row & step & reduction)];
    assert (op = n) by (rewrite (number _ _ actual), (number _ _ row); reflexivity); subst n.
  - left. exists v. auto.
  - right. auto.
Qed.

Print Assumptions execute.
