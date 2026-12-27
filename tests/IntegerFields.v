(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Strings.Byte Arith Lia ZArith.
From Proof Require Import IndexDecoding FunctionBridge BodyStream.
Import ListNotations.
Local Open Scope bool_scope.

(* Core 1.0 §5.2.2. A terminal contributes a number in [0,127]
   or [-64,63]. Each preceding byte contributes seven low bits.
   This relation computes the mathematical value and permits padding. *)
Definition digit (b : Byte.byte) := Byte.to_nat b.
Definition fits sign bits (n : Z) :=
  if sign : bool then
    let half := Z.of_nat (2 ^ (bits - 1)) in (- half <= n < half)%Z
  else (0 <= n < Z.of_nat (2 ^ bits))%Z.

Inductive leb128 (sign : bool) : nat -> list Byte.byte -> Z -> Prop :=
| positive bits b :
    digit b < (if sign then 64 else 128) ->
    fits sign bits (Z.of_nat (digit b)) ->
    leb128 sign bits [b] (Z.of_nat (digit b))
| negative bits b :
    sign = true -> 64 <= digit b < 128 ->
    fits sign bits (Z.of_nat (digit b) - 128) ->
    leb128 sign bits [b] (Z.of_nat (digit b) - 128)
| group bits b rest n :
    128 <= digit b -> 7 < bits -> leb128 sign (bits-7) rest n ->
    leb128 sign bits (b :: rest) (Z.of_nat (digit b-128) + 128*n).

Definition value sign field :=
  if sign : bool then signed_value (bytes field)
  else Z.of_nat (IndexDecoding.index (bytes field)).

Lemma last_digit sign bits b :
  terminal sign bits (digit b) = true <->
  digit b < 128 /\ leb128 sign bits [b] (value sign [b]).
Proof.
  unfold terminal, value, signed_value, digit, cond, ltb, leb.
  cbn [bytes map signed_digits IndexDecoding.index]. unfold cond, ltb.
  split.
  - destruct sign.
    + rewrite Bool.orb_true_iff, !Bool.andb_true_iff, !Nat.ltb_lt, !Nat.leb_le.
      intros [[small hi]|[[big low] lo]].
      * assert (lt : Byte.to_nat b < 128) by lia.
        rewrite (proj2 (Nat.ltb_lt _ _) lt), (proj2 (Nat.ltb_lt _ _) small), Z.sub_0_r.
        split; [assumption|]. apply positive; [assumption|].
        cbn [fits]. unfold digit. lia.
      * rewrite (proj2 (Nat.ltb_lt _ _) low), (proj2 (Nat.ltb_ge _ _) big).
        split; [assumption|]. apply negative; [reflexivity|unfold digit; lia|].
        cbn [fits]. unfold digit. lia.
    + rewrite Bool.andb_true_iff, !Nat.ltb_lt. intros [small hi].
      rewrite (proj2 (Nat.ltb_lt _ _) small). split; [assumption|].
      apply positive; [assumption|]. cbn [fits]. unfold digit. lia.
  - intros [small enc]. inversion enc; subst; unfold digit in *; cbn [fits] in *.
    + destruct sign; cbn [fits] in *;
        repeat rewrite Bool.orb_true_iff; repeat rewrite Bool.andb_true_iff;
        repeat rewrite Nat.ltb_lt; repeat rewrite Nat.leb_le; lia.
    + cbn [fits] in *. rewrite Bool.orb_true_iff, !Bool.andb_true_iff,
        !Nat.ltb_lt, !Nat.leb_le. lia.
    + lia.
Qed.

Lemma group_value sign b rest :
  128 <= digit b ->
  value sign (b :: rest) = (Z.of_nat (digit b-128) + 128 * value sign rest)%Z.
Proof.
  unfold digit, value, signed_value. cbn [bytes map signed_digits IndexDecoding.index].
  unfold cond, ltb. intros hi. rewrite (proj2 (Nat.ltb_ge _ _) hi).
  destruct sign; [destruct (signed_digits _)|]; cbn [fst snd]; rewrite Nat2Z.inj_add, !Nat2Z.inj_mul; lia.
Qed.

Lemma written sign bits raw n :
  leb128 sign bits raw n ->
  IndexDecoding.width sign bits (bytes raw) = Some (length raw) /\ value sign raw = n.
Proof.
  intros enc. induction enc as [bits b small range|bits b -> bounds range|bits b rest n high space enc [len val]].
  - destruct sign; unfold digit in *; cbn [fits] in *;
      unfold value, signed_value; cbn [length bytes map width terminal IndexDecoding.index signed_digits];
      unfold cond, ltb, leb; repeat match goal with
      | |- context [Nat.ltb ?a ?b] => rewrite (proj2 (Nat.ltb_lt a b) ltac:(lia))
      end; split; try reflexivity; lia.
  - unfold digit in *. cbn [fits] in *.
    unfold value, signed_value. cbn [length bytes map width terminal signed_digits]. unfold cond, ltb, leb.
    rewrite (proj2 (Nat.ltb_lt (Byte.to_nat b) 128) ltac:(lia)),
      (proj2 (Nat.ltb_ge (Byte.to_nat b) 64) ltac:(lia)),
      (proj2 (Nat.leb_le 64 (Byte.to_nat b)) ltac:(lia)),
      (proj2 (Nat.leb_le (128 - 2 ^ (bits - 1)) (Byte.to_nat b)) ltac:(lia)). split; reflexivity.
  - split; [|now rewrite (group_value _ _ _ high), val].
    cbn [length bytes map width]. unfold cond, ltb.
    unfold digit in high. rewrite (proj2 (Nat.ltb_ge _ _) high), (proj2 (Nat.ltb_lt _ _) space), len, Nat.add_1_r. reflexivity.
Qed.

Lemma parsed sign bits raw :
  IndexDecoding.width sign bits (bytes raw) = Some (length raw) ->
  leb128 sign bits raw (value sign raw).
Proof.
  revert bits. induction raw as [|b rest ih]; intros bits; [discriminate|].
  cbn [bytes map length width]. unfold cond, ltb.
  destruct (Nat.ltb (Byte.to_nat b) 128) eqn:flag.
  - destruct (terminal sign bits (Byte.to_nat b)) eqn:last; [|discriminate].
    intros [= size]. apply (proj1 (last_digit _ _ b)) in last.
    destruct rest; [exact (proj2 last)|discriminate].
  - destruct (Nat.ltb 7 bits) eqn:more; [|discriminate].
    destruct (IndexDecoding.width sign (bits-7) (bytes rest)) eqn:len; [|discriminate].
    rewrite Nat.add_1_r. intros [= ->]. apply Nat.ltb_ge in flag. apply Nat.ltb_lt in more.
    rewrite (group_value _ _ _ flag). now apply group; [| |apply ih].
Qed.

Theorem exact_integer sign bits raw n :
  leb128 sign bits raw n <->
  IndexDecoding.width sign bits (bytes raw) = Some (length raw) /\ value sign raw = n.
Proof. split; [apply written|intros [len <-]; now apply parsed]. Qed.

Theorem exact_index input i tail :
  field_at input i tail <->
  exists raw, input = raw ++ tail /\ leb128 false 32 raw (Z.of_nat i).
Proof.
  split.
  - unfold field_at, read. destruct (IndexDecoding.width _ _ _) as [n|] eqn:len; [|discriminate].
    intros [= <- suffix]. exists (firstn n input). split.
    + unfold drop, bytes in suffix. rewrite skipn_map in suffix.
      apply bytes_inj in suffix. subst tail. symmetry. apply firstn_skipn.
    + apply exact_integer. split; [exact (proj1 (proj2 (cut_width _ _ _ _ len)))|].
      unfold value, take, bytes. now rewrite firstn_map.
  - intros (raw & -> & enc). destruct (written _ _ _ _ enc) as [len val].
    unfold field_at, read, value, take, drop, bytes in *.
    apply Nat2Z.inj in val. rewrite map_app, (proj1 (proj2 (prefix _ _ _ _ len) _)).
    rewrite firstn_app, skipn_app, !map_length, Nat.sub_diag, firstn_map, skipn_map,
      firstn_all, skipn_all, app_nil_r. now rewrite val.
Qed.

Print Assumptions exact_integer.
Print Assumptions exact_index.
