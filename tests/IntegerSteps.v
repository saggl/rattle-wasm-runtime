(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith Lia ZArith.
From Wasm Require Import datatypes operations opsem interpreter_func.
From Proof Require Import IndexDecoding FunctionBridge BodyStream MemoryExecution FrameSteps NumericSteps.
From Proof Require GlobalValues.
Import ListNotations interpreter_func.EmptyHost.
Local Open Scope bool_scope.
Local Notation word := GlobalValues.word.

(* The reference computes a Euclidean modulus and adjusts it to have
   the sign of the dividend. CoreInteger uses truncation toward zero. *)
Local Open Scope Z_scope.
Lemma adjusted_mod a b :
  b <> 0 ->
  (let r := a mod b in
   if Z.eqb r 0 then r else
   match r >=? 0, a >=? 0 with
   | true,true | false,false => r
   | _,_ => r-b
   end) = Z.rem a b.
Proof.
  intros nz. cbn zeta. destruct (Z.eqb (a mod b) 0) eqn:zero.
  { apply Z.eqb_eq in zero. rewrite zero. symmetry. now apply Z.rem_mod_eq_0. }
  apply Z.eqb_neq in zero.
  pose proof (Z.rem_bound_abs a b nz) as small.
  pose proof (Z.div_mod a b nz) as div.
  pose proof (Z.quot_rem a b nz) as quot.
  assert (bound : 0 < b -> 0 <= a mod b < b) by apply Z.mod_pos_bound.
  assert (neg : b < 0 -> b < a mod b <= 0) by apply Z.mod_neg_bound.
  assert (uniq : forall r q, Z.abs (r - Z.rem a b) < Z.abs b -> a = b * q + r ->
      r = Z.rem a b).
  { intros r q close eq. assert (same : r - Z.rem a b = b * (a ÷ b - q)) by nia.
    rewrite same, Z.abs_mul in close. destruct (Z.eq_dec (a ÷ b - q) 0); [nia|].
    assert (1 <= Z.abs (a ÷ b - q)) by lia. nia. }
  destruct (Z.geb_spec a 0) as [pos|minus];
    [pose proof (Z.rem_nonneg _ _ nz pos)|pose proof (Z.rem_nonpos a b nz ltac:(lia))];
    destruct (Z.geb_spec (a mod b) 0);
    first [apply (uniq _ (a/b)); [lia|assumption] | apply (uniq _ (a/b+1)); [lia|nia]].
Qed.

Lemma bit_bounds n x y :
  0 < n -> 0 <= x < 2 ^ n -> 0 <= y < 2 ^ n ->
  0 <= Z.land x y < 2 ^ n /\ 0 <= Z.lor x y < 2 ^ n /\ 0 <= Z.lxor x y < 2 ^ n.
Proof.
  intros size [x0 x1] [y0 y1].
  assert (lt : forall a, 0 <= a -> a < 2 ^ n -> Z.log2 a < n).
  { intros a nonneg small. destruct (Z.eq_dec a 0) as [->|ne]; [exact size|].
    now apply Z.log2_lt_pow2; [lia|]. }
  assert (back : forall a, 0 <= a -> Z.log2 a < n -> 0 <= a < 2 ^ n).
  { intros a nonneg small. split; [assumption|].
    apply Z.log2_lt_cancel. now rewrite Z.log2_pow2 by lia. }
  pose proof (lt _ x0 x1). pose proof (lt _ y0 y1).
  pose proof (Z.log2_land _ _ x0 y0). pose proof (Z.log2_lor _ _ x0 y0).
  pose proof (Z.log2_lxor _ _ x0 y0).
  split; [|split]; apply back; try lia.
  - apply Z.land_nonneg. auto.
  - apply Z.lor_nonneg. auto.
  - apply Z.lxor_nonneg. tauto.
Qed.
Local Close Scope Z_scope.

Definition arithmetic_ops :=
  [BOI_add;BOI_sub;BOI_mul;BOI_div SX_S;BOI_div SX_U;BOI_rem SX_S;BOI_rem SX_U;
   BOI_and;BOI_or;BOI_xor;BOI_shl;BOI_shr SX_S;BOI_shr SX_U;BOI_rotl;BOI_rotr].

Definition shift r := match r with BOI_shl | BOI_shr _ => true | _ => false end.

(* Specify shifts by the source of each destination bit. Negative
   indices read as zero. Only arithmetic right shift repeats the sign. *)
Definition shift_bit width r x y i :=
  let k := Z.of_nat (y mod width) in
  let n := Z.of_nat width in
  let bit := Z.testbit (Z.of_nat x) in
  match r with
  | BOI_shl => bit (i-k)%Z
  | BOI_shr SX_U => if (i+k <? n)%Z then bit (i+k)%Z else false
  | BOI_shr SX_S => bit (Z.min (i+k) (n-1))
  | _ => false
  end.

(* Instantiate one proof at the two concrete WasmCert word modules.
   The module type includes their CompCert definitions and lemmas. *)
Module Type Word (WS : Integers.WORDSIZE).
Include Wasm_int.Make WS.
End Word.

Module Arithmetic (WS : Integers.WORDSIZE) (W : Word WS).
Local Notation n := W.wordsize.
Definition bits x := Z.to_nat (W.unsigned x).
Definition int_type := Wasm_int.Pack W.class.

Lemma modulus : (2 ^ Z.of_nat n)%Z = W.modulus.
Proof. rewrite W.modulus_power, two_p_equiv. reflexivity. Qed.

Lemma half : Z.of_nat (2 ^ (n-1)) = W.half_modulus.
Proof.
  assert (pos : n <> 0) by exact WS.wordsize_not_zero.
  unfold W.half_modulus. rewrite <- modulus, Nat2Z.inj_pow, Nat2Z.inj_sub by lia.
  change (Z.of_nat 2) with 2%Z. change (Z.of_nat 1) with 1%Z.
  replace (2 ^ Z.of_nat n)%Z with (2 ^ (Z.of_nat n-1) * 2)%Z.
  - now rewrite Z.div_mul by lia.
  - rewrite Z.mul_comm, <- Z.pow_succ_r by lia. now replace (Z.succ (Z.of_nat n - 1)) with (Z.of_nat n) by lia.
Qed.

Lemma bits_unsigned x : Z.of_nat (bits x) = W.unsigned x.
Proof. unfold bits. apply Z2Nat.id. apply W.unsigned_range. Qed.

Lemma bits_signed x : signed n (bits x) = W.signed x.
Proof.
  unfold signed, W.signed. rewrite bits_unsigned, modulus.
  destruct (Nat.ltb _ _) eqn:lt; destruct Coqlib.zlt; try reflexivity;
    [apply Nat.ltb_lt in lt; apply Nat2Z.inj_lt in lt|
     apply Nat.ltb_ge in lt; apply Nat2Z.inj_le in lt];
    rewrite half, bits_unsigned in lt; lia.
Qed.

Lemma bits_repr z : bits (W.repr z) = unsigned n z.
Proof. unfold bits, unsigned. now rewrite W.unsigned_repr_eq, modulus. Qed.

Lemma wrap z : (z mod 2 ^ n) = bits (W.repr (Z.of_nat z)).
Proof.
  rewrite bits_repr. unfold unsigned. apply Nat2Z.inj.
  rewrite Nat2Z.inj_mod, Nat2Z.inj_pow, Z2Nat.id; [reflexivity|].
  apply Z.mod_pos_bound. rewrite modulus. pose proof W.modulus_pos. lia.
Qed.

Lemma bits_small x : bits x < 2 ^ n.
Proof.
  apply Nat2Z.inj_lt. rewrite Nat2Z.inj_pow, bits_unsigned.
  change (Z.of_nat 2) with 2%Z. rewrite modulus. apply W.unsigned_range.
Qed.

Lemma no_wrap z : z < 2 ^ n -> z = bits (W.repr (Z.of_nat z)).
Proof. intros bound. now rewrite <- wrap, Nat.mod_small. Qed.

Lemma signed_zero y : eqb (bits y) 0 = Z.eqb (W.signed y) 0.
Proof.
  unfold eqb. rewrite <- bits_signed. unfold signed.
  pose proof (bits_small y) as bound. apply Nat2Z.inj_lt in bound.
  rewrite Nat2Z.inj_pow in bound. change (Z.of_nat 2) with 2%Z in bound.
  assert (pos : 0 < 2 ^ (n-1)) by (pose proof (Nat.pow_nonzero 2 (n-1) ltac:(lia)); lia).
  destruct (Nat.ltb _ _) eqn:lt; [apply Nat.ltb_lt in lt|apply Nat.ltb_ge in lt];
    destruct (Nat.eqb (bits y) 0) eqn:zero;
    [apply Nat.eqb_eq in zero|apply Nat.eqb_neq in zero|apply Nat.eqb_eq in zero|apply Nat.eqb_neq in zero];
    try apply Z.eqb_eq; try apply Z.eqb_neq; lia.
Qed.

Lemma ssr_equal (x y : Z) : eqtype.eq_op x y = Z.eqb x y.
Proof.
  destruct (eqtype.eq_op x y) eqn:test.
  - rewrite (ssrbool.elimT eqtype.eqP test). now rewrite Z.eqb_refl.
  - symmetry. apply Z.eqb_neq. intros ->. now rewrite eqtype.eq_refl in test.
Qed.

Lemma division_signed x y :
  quotient n (bits x) (bits y) = option_map bits (W.idiv_s x y).
Proof.
  unfold quotient, W.idiv_s. rewrite !bits_signed, half, signed_zero, !ssr_equal.
  change (Z.of_nat 0) with 0%Z.
  destruct (Z.eqb (W.signed y) 0); [reflexivity|].
  destruct (Z.eqb _ _); [reflexivity|]. cbn [option_map]. now rewrite bits_repr.
Qed.

Lemma remainder_signed x y :
  cond (eqb (bits y) 0) None (Some (unsigned n (Z.rem (signed n (bits x)) (signed n (bits y))))) =
    option_map bits (W.irem_s x y).
Proof.
  unfold W.irem_s. rewrite !bits_signed, signed_zero, !ssr_equal.
  change (Z.of_nat 0) with 0%Z.
  destruct (Z.eqb (W.signed y) 0) eqn:zero; [reflexivity|].
  apply Z.eqb_neq in zero. cbn [option_map cond]. now rewrite bits_repr, adjusted_mod.
Qed.

Lemma unsigned_zero y : eqb (bits y) 0 = W.eq y W.zero.
Proof.
  unfold W.eq, eqb. rewrite W.unsigned_zero. rewrite <- bits_unsigned.
  destruct (Coqlib.zeq _ _); [apply Nat.eqb_eq|apply Nat.eqb_neq]; lia.
Qed.

Lemma small_div x y : bits x / y < 2 ^ n.
Proof.
  destruct y; [change (bits x / 0) with 0; pose proof (bits_small x); lia|].
  pose proof (Nat.div_le_compat_l (bits x) 1 (S y) ltac:(lia)) as le.
  rewrite Nat.div_1_r in le. pose proof (bits_small x). lia.
Qed.

Lemma division_unsigned x y :
  cond (eqb (bits y) 0) None (Some (bits x / bits y)) = option_map bits (W.idiv_u x y).
Proof.
  unfold W.idiv_u, W.divu. rewrite <- unsigned_zero.
  destruct (eqb _ _); [reflexivity|]. cbn [option_map cond]. f_equal.
  pose proof (no_wrap _ (small_div x (bits y))) as div.
  now rewrite Nat2Z.inj_div, !bits_unsigned in div.
Qed.

Lemma remainder_unsigned x y :
  cond (eqb (bits y) 0) None (Some (bits x mod bits y)) = option_map bits (W.irem_u x y).
Proof.
  unfold W.irem_u, W.modu. rewrite <- unsigned_zero.
  destruct (eqb _ _) eqn:zero; [reflexivity|]. cbn [option_map cond]. f_equal.
  apply Nat.eqb_neq in zero.
  pose proof (no_wrap _ (Nat.lt_trans _ _ _ (Nat.mod_upper_bound (bits x) _ zero)
    (bits_small y))) as rem.
  now rewrite Nat2Z.inj_mod, !bits_unsigned in rem.
Qed.

Lemma bit_op f x y :
  (0 <= f (W.unsigned x) (W.unsigned y) < W.modulus)%Z ->
  bitwise f (bits x) (bits y) = bits (W.repr (f (W.unsigned x) (W.unsigned y))).
Proof.
  intros bound. unfold bitwise. rewrite !bits_unsigned.
  unfold bits. now rewrite W.unsigned_repr_eq, Z.mod_small.
Qed.

Definition masked y := W.repr (W.unsigned y mod W.zwordsize).
Lemma shift_count y :
  W.unsigned (masked y) = Z.of_nat (bits y mod n).
Proof.
  unfold masked. rewrite W.unsigned_repr_eq, Nat2Z.inj_mod, bits_unsigned.
  pose proof W.wordsize_pos. pose proof W.wordsize_modulus.
  rewrite Z.mod_small; [reflexivity|].
  pose proof (Z.mod_pos_bound (W.unsigned y) W.zwordsize ltac:(lia)).
  unfold W.zwordsize in *. lia.
Qed.

Lemma join_bits x a b :
  a+b = n ->
  (bits x * 2 ^ a + bits x / 2 ^ b) mod 2 ^ n =
  bits (W.repr (Z.lor (Z.shiftl (W.unsigned x) (Z.of_nat a))
                      (Z.shiftr (W.unsigned x) (Z.of_nat b)))).
Proof.
  intros size. rewrite wrap, Nat2Z.inj_add, Nat2Z.inj_mul, Nat2Z.inj_div, !Nat2Z.inj_pow,
    !bits_unsigned. change (Z.of_nat 2) with 2%Z.
  rewrite <- Z.shiftl_mul_pow2, <- Z.shiftr_div_pow2 by lia.
  assert (separate : Z.land (Z.shiftl (W.unsigned x) (Z.of_nat a))
    (Z.shiftr (W.unsigned x) (Z.of_nat b)) = 0%Z).
  { apply Z.bits_inj. intros i. rewrite Z.bits_0.
    destruct (Z_lt_ge_dec i 0) as [neg|pos]; [now rewrite Z.testbit_neg_r|].
    rewrite Z.land_spec, Z.shiftl_spec, Z.shiftr_spec by lia.
    destruct (Z_lt_ge_dec i (Z.of_nat a)).
    - rewrite Z.testbit_neg_r by lia. reflexivity.
    - rewrite (Z.bits_above_log2 _ (i + Z.of_nat b)); [now rewrite Bool.andb_false_r|apply W.unsigned_range|].
      destruct (Z.eq_dec (W.unsigned x) 0) as [->|nz].
      + change (Z.log2 0) with 0%Z. pose proof W.wordsize_pos. unfold W.zwordsize in *. lia.
      + pose proof (W.unsigned_range x) as range. rewrite <- modulus in range.
        assert (Z.log2 (W.unsigned x) < Z.of_nat n)%Z by (apply Z.log2_lt_pow2; lia).
        lia. }
  now rewrite Z.add_nocarry_lxor, Z.lxor_lor by assumption.
Qed.

Lemma rotate_left x y :
  let k := bits y mod n in
  (bits x * 2 ^ k + bits x / 2 ^ (n-k)) mod 2 ^ n = bits (W.rol x y).
Proof.
  intros k. assert (small : k < n) by (apply Nat.mod_upper_bound; exact WS.wordsize_not_zero).
  rewrite join_bits by lia. unfold W.rol, k.
  rewrite Nat2Z.inj_sub by lia. now rewrite Nat2Z.inj_mod, bits_unsigned.
Qed.

Lemma rotate_right x y :
  let k := bits y mod n in
  (bits x * 2 ^ (n-k) + bits x / 2 ^ k) mod 2 ^ n = bits (W.ror x y).
Proof.
  intros k. assert (small : k < n) by (apply Nat.mod_upper_bound; exact WS.wordsize_not_zero).
  rewrite join_bits by lia. unfold W.ror, k.
  rewrite Nat2Z.inj_sub by lia. now rewrite Nat2Z.inj_mod, bits_unsigned, Z.lor_comm.
Qed.

Definition rhs (r : binop_i) y :=
  match r with BOI_shl | BOI_shr _ => masked y | _ => y end.

Lemma shift_rule r x y :
  shift r = true ->
  match app_binop_i (e:=int_type) r x (rhs r y) with
  | Some v => forall i, (0 <= i < W.zwordsize)%Z ->
      W.testbit v i = shift_bit n r (bits x) (bits y) i
  | None => False
  end.
Proof.
  intros valid. destruct r; try discriminate; try destruct s;
    intros i range; unfold shift_bit; rewrite bits_unsigned.
  - etransitivity; [exact (W.bits_shl x (masked y) i range)|]. rewrite shift_count.
    destruct (Coqlib.zlt _ _); [now rewrite Z.testbit_neg_r by lia|reflexivity].
  - etransitivity; [exact (W.bits_shr x (masked y) i range)|]. rewrite shift_count.
    unfold W.zwordsize,W.testbit. destruct (Coqlib.zlt _ _); f_equal; lia.
  - etransitivity; [exact (W.bits_shru x (masked y) i range)|]. rewrite shift_count.
    unfold W.zwordsize. destruct (Coqlib.zlt _ _),
      (Z.ltb_spec (i + Z.of_nat (bits y mod n)) (Z.of_nat n)); first [reflexivity|lia].
Qed.

Lemma result x y k r :
  nth_error arithmetic_ops k = Some r ->
  calculate_int n k (bits x) (bits y) =
    option_map bits (app_binop_i (e:=int_type) r x (rhs r y)).
Proof.
  intros row.
  pose proof (W.unsigned_range x) as X. pose proof (W.unsigned_range y) as Y.
  pose proof W.wordsize_pos as pos. unfold W.zwordsize in pos.
  rewrite <- modulus in X,Y.
  destruct (bit_bounds _ _ _ (Z.gt_lt _ _ pos) X Y) as [land [lor lxor]].
  rewrite modulus in land,lor,lxor.
  do 15 (try (destruct k as [|k]; [injection row as <-|])).
  all: try (destruct k; discriminate).
  all: cbn [calculate_int cond eqb Nat.eqb rhs]; try apply division_signed;
    try apply division_unsigned; try apply remainder_signed; try apply remainder_unsigned.
  all: unfold app_binop_i; cbn [int_type W.class W.cT W.Tmixin
    Wasm_int.int_add Wasm_int.int_sub Wasm_int.int_mul Wasm_int.int_and Wasm_int.int_or
    Wasm_int.int_xor Wasm_int.int_shl Wasm_int.int_shr_s Wasm_int.int_shr_u
    Wasm_int.int_rotl Wasm_int.int_rotr option_map]; f_equal.
  - now rewrite wrap, Nat2Z.inj_add, !bits_unsigned.
  - unfold W.isub, W.sub, difference. now rewrite bits_repr, !bits_unsigned.
  - now rewrite wrap, Nat2Z.inj_mul, !bits_unsigned.
  - now apply bit_op.
  - now apply bit_op.
  - now apply bit_op.
  - unfold W.ishl, W.shl. rewrite shift_count, Z.shiftl_mul_pow2 by lia.
    now rewrite wrap, Nat2Z.inj_mul, Nat2Z.inj_pow, bits_unsigned.
  - unfold W.shr, floor_div. rewrite shift_count, Z.shiftr_div_pow2 by lia.
    now rewrite bits_repr, Nat2Z.inj_pow, bits_signed.
  - unfold W.ishr_u, W.shru. rewrite shift_count, Z.shiftr_div_pow2 by lia.
    pose proof (no_wrap _ (small_div x (2 ^ (bits y mod n)))) as div.
    now rewrite Nat2Z.inj_div, Nat2Z.inj_pow, bits_unsigned in div.
  - apply rotate_left.
  - apply rotate_right.
Qed.

(* CompCert lists the set-bit positions from low to high. WasmCert
   expands that sparse list with the most significant bit first. *)
Local Notation positions := (@ssrbool.mem Z (seq.seq_predType Z_eqType)).
Lemma position k x start p :
  p < k ->
  ssrbool.in_mem (start + Z.of_nat p)%Z (positions (Zbits.Z_one_bits k x start)) =
    Z.testbit x (Z.of_nat p).
Proof.
  revert x start p. induction k as [|k ih]; intros x start p lt; [lia|].
  cbn [Zbits.Z_one_bits]. destruct p as [|p].
  - assert (unset : ssrbool.in_mem start (positions
       (Zbits.Z_one_bits k (Z.div2 x) (start+1))) = false).
    { destruct (ssrbool.in_mem _ _) eqn:hit; [|reflexivity].
      apply W.Zbits_Z_one_bits_range in hit. lia. }
    change (Z.of_nat 0) with 0%Z. rewrite Z.add_0_r, Z.bit0_odd.
    destruct (Z.odd x); [now rewrite seq.in_cons, eqtype.eq_refl|assumption].
  - replace (start + Z.of_nat (S p))%Z with (start + 1 + Z.of_nat p)%Z by lia.
    pose proof (ih (Z.div2 x) (start+1)%Z p ltac:(lia)) as bit.
    rewrite Z.div2_div, Z.div2_bits, <- Nat2Z.inj_succ, <- Z.div2_div in bit by lia.
    destruct (Z.odd x); [|assumption]. rewrite seq.in_cons, ssr_equal.
    rewrite (proj2 (Z.eqb_neq (start + 1 + Z.of_nat p) start) ltac:(lia)). exact bit.
Qed.

Lemma low_size k x : seq.size (bits_low k x) = k.
Proof. unfold bits_low. now rewrite seq.size_map, seq.size_iota. Qed.

Lemma low_bit k x i : i < k ->
  seq.nth false (bits_low k x) i = Z.testbit (Z.of_nat x) (Z.of_nat i).
Proof.
  intros lt. unfold bits_low.
  rewrite (seq.nth_map 0); [|rewrite seq.size_iota; now apply (ssrbool.introT ssrnat.ltP)].
  rewrite seq.nth_iota by now apply (ssrbool.introT ssrnat.ltP).
  now rewrite ssrnat.add0n.
Qed.

Lemma represented x : W.convert_to_bits x = seq.rev (bits_low n (bits x)).
Proof.
  apply (@seq.eq_from_nth bool false).
  - now rewrite W.convert_to_bits_size, seq.size_rev, low_size.
  - intros i lt. rewrite W.convert_to_bits_size in lt.
    rewrite W.convert_to_bits_nth by assumption.
    rewrite seq.nth_rev by now rewrite low_size.
    apply (ssrbool.elimT ssrnat.ltP) in lt. rewrite low_size, !ssrnat.subnE.
    change (ssrnat.subn_rec n (S i)) with (n - S i).
    change (ssrnat.subn_rec (ssrnat.subn_rec n i) 1) with (n-i-1).
    replace (n-i-1) with (n - S i) by lia.
    rewrite low_bit by lia. rewrite bits_unsigned.
    exact (position n (W.unsigned x) 0%Z (n-S i) ltac:(lia)).
Qed.

Lemma low_cons k x :
  bits_low (S k) x = Z.odd (Z.of_nat x) :: bits_low k (x/2).
Proof.
  apply (@seq.eq_from_nth bool false).
  - rewrite low_size. cbn [seq.size]. now rewrite low_size.
  - intros [|i] lt; rewrite low_size in lt; apply (ssrbool.elimT ssrnat.ltP) in lt.
    + rewrite low_bit by lia. apply Z.bit0_odd.
    + cbn [seq.nth]. rewrite !low_bit by lia.
      rewrite Nat2Z.inj_div, Nat2Z.inj_succ. symmetry. now apply Z.div2_bits; lia.
Qed.

Lemma trailing_bits k x : trailing k x = seq.find (fun b => b) (bits_low k x).
Proof.
  revert x. induction k as [|k ih]; intros x; [reflexivity|].
  rewrite low_cons. cbn [trailing seq.find]. rewrite ih, Nat.add_1_r.
  assert (odd : Z.of_nat (x mod 2) = if Z.odd (Z.of_nat x) then 1%Z else 0%Z).
  { rewrite Nat2Z.inj_mod. apply Zmod_odd. }
  destruct (Z.odd (Z.of_nat x)); unfold eqb, cond;
    [rewrite (proj2 (Nat.eqb_neq (x mod 2) 0) ltac:(lia))|rewrite (proj2 (Nat.eqb_eq (x mod 2) 0) ltac:(lia))];
    reflexivity.
Qed.

Lemma small_count k : k <= n -> k = bits (W.repr (Z.of_nat k)).
Proof.
  intros bound. apply no_wrap. apply Nat2Z.inj_lt. rewrite Nat2Z.inj_pow.
  change (Z.of_nat 2) with 2%Z. rewrite modulus.
  pose proof W.wordsize_modulus. lia.
Qed.

Lemma counts x k r :
  nth_error [UOI_clz;UOI_ctz;UOI_popcnt] k = Some r ->
  count_int n k (bits x) = bits (app_unop_i (e:=int_type) r x).
Proof.
  intros row.
  assert (test : ssrfun.eqfun (fun b : bool => @eqtype.eq_op eqtype.bool_eqType b true) (fun b => b)) by
    (intros []; reflexivity).
  destruct k as [|[|[|k]]]; inversion row; subst; clear row; try (destruct k; discriminate).
  - change (leading_zeros n (bits x) = bits (W.clz x)).
    unfold W.clz, leading_zeros. rewrite represented, (seq.eq_find test).
    apply small_count. rewrite <- (low_size n (bits x)) at 2.
    rewrite <- seq.size_rev. apply (ssrbool.elimT ssrnat.leP). apply seq.find_size.
  - change (trailing n (bits x) = bits (W.ctz x)).
    unfold W.ctz. rewrite represented, seq.revK, (seq.eq_find test), trailing_bits.
    apply small_count. rewrite <- (low_size n (bits x)) at 2.
    apply (ssrbool.elimT ssrnat.leP). apply seq.find_size.
  - change (count_places n (bit_at (bits x)) = bits (W.popcnt x)).
    unfold W.popcnt, count_places, bits_low. rewrite represented, seq.count_rev, (seq.eq_count test).
    unfold bits_low. rewrite seq.count_map. apply small_count.
    rewrite <- (seq.size_iota 0 n) at 2. apply (ssrbool.elimT ssrnat.leP). apply seq.count_size.
Qed.

Lemma unmasked y : bits y < n -> masked y = y.
Proof.
  intros bound. unfold masked.
  rewrite Z.mod_small; [apply W.repr_unsigned|].
  unfold W.zwordsize. rewrite <- bits_unsigned. lia.
Qed.
End Arithmetic.

Module A32 := Arithmetic Integers.Wordsize_32 Wasm_int.Int32.
Module A64 := Arithmetic Integers.Wordsize_64 Wasm_int.Int64.

Local Opaque Nat.pow calculate_int count_int.
Definition pair width := integer_pair (by_width width 70 81) width.

(* The pinned reference leaves shift counts unmasked, whereas Core
   takes the low five or six bits. Only these three operators need an
   adjusted operand. The original WasmCert step follows for counts
   already in range. *)
Definition argument r y :=
  match y with
  | VAL_int32 w => VAL_int32 (A32.rhs r w)
  | VAL_int64 w => VAL_int64 (A64.rhs r w)
  | _ => y
  end.
Definition compatible width r y :=
  match r with BOI_shl | BOI_shr _ => word y < width | _ => True end.

Lemma original width x y r :
  pair width x y -> compatible width r y -> argument r y = y.
Proof.
  unfold pair, compatible. intros typed ok. inversion typed; subst;
    destruct r; try reflexivity; cbn [argument A32.rhs A64.rhs]; f_equal;
    first [apply A32.unmasked|apply A64.unmasked]; exact ok.
Qed.

Lemma arithmetic_value width x y k r :
  pair width x y -> nth_error arithmetic_ops k = Some r ->
  calculate_int width k (word x) (word y) =
    option_map word (app_binop (Binop_i r) x (argument r y)).
Proof.
  intros operands row. unfold pair in operands. inversion operands as [a b|a b]; subst.
  - transitivity (option_map A32.bits (app_binop_i (e:=i32t) r a (A32.rhs r b))).
    + exact (A32.result a b _ _ row).
    + cbn [argument app_binop]. destruct (app_binop_i _ _ _); reflexivity.
  - transitivity (option_map A64.bits (app_binop_i (e:=i64t) r a (A64.rhs r b))).
    + exact (A64.result a b _ _ row).
    + cbn [argument app_binop]. destruct (app_binop_i _ _ _); reflexivity.
Qed.

Definition base width := by_width width 106 124.
Definition count_base width := by_width width 103 121.
Definition count_ops := [UOI_clz;UOI_ctz;UOI_popcnt].

Lemma arithmetic_row width x y k r :
  pair width x y -> nth_error arithmetic_ops k = Some r ->
  FunctionBridge.numeric (base width+k) (Some (BI_binop (typeof x) (Binop_i r))).
Proof.
  intros operands row. unfold FunctionBridge.numeric, FunctionBridge.row.
  eapply opcode_row with (start:=base width-69) (n:=15) (i:=k)
    (xs:=map (fun p => (fst p,Some (BI_binop (typeof x) (Binop_i (snd p)))))
      (combine (seq (base width) (length arithmetic_ops)) arithmetic_ops)).
  - unfold pair in operands. inversion operands; subst; vm_compute; reflexivity.
  - rewrite nth_error_map, (numbered _ _ _ _ row). reflexivity.
Qed.

Lemma count_row width x k r :
  pair width x x -> nth_error count_ops k = Some r ->
  FunctionBridge.numeric (count_base width+k) (Some (BI_unop (typeof x) (Unop_i r))).
Proof.
  intros operands row. unfold FunctionBridge.numeric, FunctionBridge.row.
  eapply opcode_row with (start:=count_base width-69) (n:=3) (i:=k)
    (xs:=map (fun p => (fst p,Some (BI_unop (typeof x) (Unop_i (snd p)))))
      (combine (seq (count_base width) (length count_ops)) count_ops)).
  - unfold pair in operands. inversion operands; subst; vm_compute; reflexivity.
  - rewrite nth_error_map, (numbered _ _ _ _ row). reflexivity.
Qed.

Lemma arithmetic_dispatch width x y k r :
  pair width x y -> nth_error arithmetic_ops k = Some r ->
  binary_value (base width+k) (word x) (word y) =
    calculate_int width k (word x) (word y).
Proof.
  intros operands row.
  assert (bound : k < 15) by (change (k < length arithmetic_ops); apply nth_error_Some; congruence).
  assert (range : 106 <= base width+k < 139).
  { unfold pair in operands. inversion operands; subst;
      [change (106 <= 106+k < 139)|change (106 <= 124+k < 139)]; lia. }
  unfold binary_value, ltb.
  rewrite (proj2 (Nat.ltb_ge (base width+k) 91) ltac:(lia)),
    (proj2 (Nat.ltb_ge (base width+k) 103) ltac:(lia)),
    (proj2 (Nat.ltb_lt (base width+k) 139) ltac:(lia)).
  cbn [cond]. unfold pair in operands. inversion operands; subst.
  - change (base 32) with 106. rewrite (proj2 (Nat.ltb_lt (106+k) 124) ltac:(lia)).
    cbn [cond]. change (by_width 32 106 124) with 106. now replace (106+k-106) with k by lia.
  - change (base 64) with 124. rewrite (proj2 (Nat.ltb_ge (124+k) 124) ltac:(lia)).
    cbn [cond]. change (by_width 64 106 124) with 124. now replace (124+k-124) with k by lia.
Qed.

Theorem arithmetic_step width x y k r stack env :
  pair width x y -> nth_error arithmetic_ops k = Some r ->
  let op := base width+k in
  let i := BI_binop (typeof x) (Binop_i r) in
  let outcome := calculate_int width k (word x) (word y) in
  instruction op [] i /\
  step (op,[]) (word y :: word x :: stack) env =
    option_map (fun v => (v :: stack,env)) outcome /\
  outcome = option_map word (app_binop (Binop_i r) x (argument r y)) /\
  (compatible width r y ->
    outcome = option_map word (app_binop (Binop_i r) x y) /\
    MemoryExecution.numeric [BI_const x;BI_const y;i] (computed (app_binop (Binop_i r) x y))).
Proof.
  intros operands row op i outcome. pose proof (arithmetic_row _ _ _ _ _ operands row) as tag.
  split; [now apply Numeric|]. split.
  - unfold step, op, outcome. rewrite (numeric_move _ _ _ _ _ _ _ tag),
      (arithmetic_dispatch _ _ _ _ _ operands row).
    destruct (calculate_int _ _ _ _); reflexivity.
  - pose proof (arithmetic_value _ _ _ _ _ operands row) as val.
    split; [assumption|]. intros ok. rewrite (original _ _ _ _ operands ok) in val.
    split; [assumption|]. apply MemoryExecution.binary; inversion operands; subst; reflexivity.
Qed.

Theorem count_step width x k r stack env :
  pair width x x -> nth_error count_ops k = Some r ->
  let op := count_base width+k in
  let i := BI_unop (typeof x) (Unop_i r) in
  let v := app_unop (Unop_i r) x in
  instruction op [] i /\
  step (op,[]) (word x :: stack) env = Some (word v :: stack,env) /\
  MemoryExecution.numeric [BI_const x;i] (MemoryExecution.one v).
Proof.
  intros operands row op i v. pose proof (count_row _ _ _ _ operands row) as tag.
  split; [now apply Numeric|]. split.
  - unfold step, op. rewrite (numeric_move _ _ _ _ _ _ _ tag).
    assert (value : count_int width k (word x) = word v).
    { unfold pair in operands. inversion operands as [a b|a b]; subst;
        [exact (A32.counts _ _ _ row)|exact (A64.counts _ _ _ row)]. }
    rewrite <- value. unfold pair in operands. inversion operands; subst;
      destruct k as [|[|[|k]]]; try reflexivity; destruct k; discriminate.
  - apply MemoryExecution.unary. inversion operands; subst; reflexivity.
Qed.

(* In v1.0, 1 << 32 yields zero at i32. Reducing the count first
   gives the Core result, one. Keep the two cases distinct. *)
Example shift_boundary :
  let x := Wasm_int.Int32.one in
  let y := Wasm_int.Int32.repr 32 in
  let run z := option_map Wasm_int.Int32.unsigned (app_binop_i (e:=i32t) BOI_shl x z) in
  run y = Some 0%Z /\ run (A32.rhs BOI_shl y) = Some 1%Z.
Proof. vm_compute. now split. Qed.

Print Assumptions arithmetic_step.
Print Assumptions count_step.
