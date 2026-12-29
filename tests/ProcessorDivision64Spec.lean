-- SPDX-License-Identifier: Apache-2.0
import ProcessorDivisionSpec

namespace ProcessorDivision64
open Isa
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def mag (a : Nat) := if a < 2^63 then a else 2^64-a



theorem word64 (a : W) : a.toNat % 18446744073709551616 = a.toNat :=
  Nat.mod_eq_of_lt a.isLt

theorem word_mag (a : W) :
    (if (if a.toNat % 18446744073709551616 < 9223372036854775808 then 1 else 0) = 0 then
        (18446744073709551616 - a.toNat) % 18446744073709551616
      else a.toNat) = mag a.toNat := by
  rw [word64]
  have := a.isLt
  by_cases h : a.toNat < 9223372036854775808
  · simp [h,mag]
  · simp only [h,ite_false,ite_true]
    unfold mag
    split <;> omega

theorem rem2_nat (a b c : W) : (Op.eval .rem2 a b c).toNat =
    ((a.toNat * 2^64 + b.toNat) % c.toNat) % 2^64 := by simp [Op.eval]

theorem div2_nat (a b c : W) : (Op.eval .div2 a b c).toNat =
    ((a.toNat * 2^64 + b.toNat) / c.toNat) % 2^64 := by simp [Op.eval]

theorem mag_bound (a : Nat) (ha : a < 2^64) : mag a < 2^64 := by
  unfold mag
  split <;> omega

theorem mag_spec (a : Nat) (ha : a < 2^64) :
    (if 2^63 ≤ a then RuntimeDivision.negate 64 a else a) = mag a := by
  unfold RuntimeDivision.negate mag
  by_cases h : a < 2^63
  · simp [h,show ¬2^63 ≤ a by omega]
  · simp only [show 2^63 ≤ a by omega,ite_true,h,ite_false]
    omega

theorem mag_nonzero (a : Nat) (ha : a < 2^64) (nz : a ≠ 0) : mag a ≠ 0 := by
  unfold mag
  split <;> omega

theorem divide_spec (x y op : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    RuntimeDivision.divide 64 (2^63) op x y =
      if y = 0 then none
      else if op = 110 then some (x/y)
      else if op = 112 then some (x%y)
      else if op = 109 ∧ x = 2^63 ∧ y = 2^64-1 then none
      else if op = 109 then
        some (if (x < 2^63 ↔ y < 2^63) then mag x / mag y
          else RuntimeDivision.negate 64 (mag x / mag y))
      else some (if x < 2^63 then mag x % mag y
          else RuntimeDivision.negate 64 (mag x % mag y)) := by
  simp only [RuntimeDivision.divide, RuntimeDivision.eqb, RuntimeDivision.leb, RuntimeDivision.ltb,
    Bool.cond_eq_ite, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    mag_spec x hx,mag_spec y hy]
  by_cases z : y = 0
  · simp [z]
  have nz := mag_nonzero y hy z
  by_cases sx : x < 2^63 <;> by_cases sy : y < 2^63
  all_goals simp_all [← Nat.not_lt,and_assoc]
theorem divide_bound (x y op v : Nat) (hx : x < 2^64) (hy : y < 2^64)
    (result : RuntimeDivision.divide 64 (2^63) op x y = some v) : v < 2^64 := by
  have negBound (a : Nat) : RuntimeDivision.negate 64 a < 2^64 := by
    unfold RuntimeDivision.negate
    omega
  rw [divide_spec x y op hx hy] at result
  split at result
  · cases result
  · split at result
    · cases result
      exact Nat.lt_of_le_of_lt (Nat.div_le_self x y) hx
    · split at result
      · cases result
        exact Nat.lt_of_le_of_lt (Nat.mod_le x y) hx
      · split at result
        · cases result
        · split at result
          · simp only [Option.some.injEq] at result
            subst v
            split
            · exact Nat.lt_of_le_of_lt (Nat.div_le_self (mag x) (mag y)) (mag_bound x hx)
            · exact negBound _
          · simp only [Option.some.injEq] at result
            subst v
            split
            · exact Nat.lt_of_le_of_lt (Nat.mod_le (mag x) (mag y)) (mag_bound x hx)
            · exact negBound _
end ProcessorDivision64
