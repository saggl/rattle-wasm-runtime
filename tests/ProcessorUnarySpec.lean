-- SPDX-License-Identifier: Apache-2.0
import Isa.Word

-- INTEGER SPECIFICATION

namespace ProcessorUnary
open Isa
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem count_low (n x : Nat) :
    RuntimeUnary.count_ones (n+1) x = x % 2 + RuntimeUnary.count_ones n (x/2) := by
  induction n generalizing x with
  | zero => simp [RuntimeUnary.count_ones]
  | succ n ih =>
    rw [RuntimeUnary.count_ones, ih, RuntimeUnary.count_ones]
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (2^n) 2]
    omega

theorem population (n x : Nat) : popAux n x = RuntimeUnary.count_ones n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [popAux, count_low, ih]

theorem pop_bound (n x : Nat) : popAux n x ≤ n := by
  induction n generalizing x with
  | zero => simp [popAux]
  | succ n ih =>
    rw [popAux]
    have := ih (x/2)
    omega

theorem count_cut (n k x : Nat) (nk : k ≤ n) (bound : x < 2^k) :
    RuntimeUnary.count_ones n x = RuntimeUnary.count_ones k x := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    by_cases h : k = n+1
    · rw [h]
    have kn : k ≤ n := by omega
    have xp : x < 2^n := Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) kn)
    rw [RuntimeUnary.count_ones, Nat.div_eq_of_lt xp, Nat.zero_mod, Nat.zero_add, ih kn]

def low32 (x : W) := W.ext x 0 32
def leading (x : W) := Op.eval .lzcnt x 0 0
def pop (x : W) := Op.eval .popcnt x 0 0

theorem low32_nat (x : W) : (low32 x).toNat = x.toNat % 2^32 := by
  simp [low32, W.ext]
  omega

theorem pop_value (x : W) : (low32 (pop x)).toNat = RuntimeUnary.count_ones 64 x.toNat := by
  have h := pop_bound 64 x.toNat
  rw [low32_nat]
  simp only [pop, Op.eval, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), population]

theorem leading_value (x : W) : (low32 (leading x)).toNat =
    if x.toNat = 0 then 64 else 64 - (x.toNat.log2+1) := by
  rw [low32_nat]
  have bound := x.isLt
  by_cases zero : x.toNat = 0
  · have eq : x = 0 := by apply BitVec.eq_of_toNat_eq; simpa using zero
    simp [leading, Op.eval, eq]
  have log := (Nat.log2_lt zero).mpr bound
  simp only [leading, Op.eval, BitVec.toNat_eq, BitVec.toNat_ofNat, BitVec.reduceToNat, zero, ite_false]
  omega

theorem leading32_value (x : W) : (low32 (leading (low32 x) - 32)).toNat =
    if x.toNat % 2^32 = 0 then 32 else 32 - ((x.toNat % 2^32).log2+1) := by
  have bound : (low32 x).toNat < 2^32 := by rw [low32_nat]; omega
  rw [low32_nat]
  by_cases zero : (low32 x).toNat = 0
  · have eq : low32 x = 0 := by apply BitVec.eq_of_toNat_eq; simpa using zero
    rw [low32_nat] at zero
    simp [leading, Op.eval, eq, zero]
  have log := (Nat.log2_lt zero).mpr bound
  simp only [leading, Op.eval, BitVec.toNat_eq, BitVec.toNat_sub,
    BitVec.toNat_ofNat, BitVec.reduceToNat, zero, ite_false]
  rw [low32_nat] at zero log ⊢
  simp only [zero, ite_false]
  omega

theorem pop32_value (x : W) : (low32 (pop (low32 x))).toNat =
    RuntimeUnary.count_ones 32 (x.toNat % 2^32) := by
  rw [pop_value, low32_nat]
  exact count_cut 64 32 _ (by decide) (Nat.mod_lt _ (by decide))

theorem low32_eq (x : W) : low32 x = (x.setWidth 32).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [low32_nat]
  simp [BitVec.toNat_setWidth]
  omega

theorem predecessor (n : Nat) (hn : 0 < n) (x : BitVec n) :
    ((x &&& -x)-1).toNat = ((x.toNat &&& RuntimeUnary.negate n x.toNat)+2^n-1)%2^n := by
  have one : (1 : BitVec n).toNat = 1 := by
    simp only [BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat]
    exact Nat.mod_eq_of_lt (by exact Nat.one_lt_two_pow (by omega))
  rw [BitVec.toNat_sub, one, BitVec.toNat_and, BitVec.toNat_neg]
  unfold RuntimeUnary.negate
  congr 1
  have pos : 0 < 2^n := Nat.pow_pos (by decide)
  omega

theorem narrow_sub (a b : W) :
    (a-b).setWidth 32 = a.setWidth 32 - b.setWidth 32 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add,
    BitVec.setWidth_add _ _ (show 32 ≤ 64 by decide),
    BitVec.setWidth_not (show 32 ≤ 64 by decide),
    BitVec.setWidth_ofNat_of_le (show 32 ≤ 64 by decide)]

theorem narrow_neg (a : W) : (-a).setWidth 32 = -(a.setWidth 32) := by
  simp

theorem ctz32_expr (x : W) : low32 (low32 (low32 x &&& low32 (0-low32 x))-1) =
    (((x.setWidth 32 &&& -(x.setWidth 32))-1).setWidth 64) := by
  simp only [low32_eq, narrow_sub, narrow_neg, BitVec.setWidth_and,
    BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide), BitVec.setWidth_eq,
    BitVec.ofNat_eq_ofNat, BitVec.setWidth_ofNat_of_le (show 32 ≤ 64 by decide),
    BitVec.zero_sub]

theorem ctz32_core (v : BitVec 32) :
    (low32 (pop (((v &&& -v)-1).setWidth 64))).toNat =
      RuntimeUnary.count_ones 32 (((v.toNat &&& RuntimeUnary.negate 32 v.toNat)+2^32-1)%2^32) := by
  rw [pop_value,BitVec.toNat_setWidth_of_le (show 32 ≤ 64 by decide),
    count_cut 64 32 _ (by decide) ((v &&& -v)-1).isLt,predecessor 32 (by decide)]

theorem ctz32_value (x : W) :
    (low32 (pop (low32 (low32 (low32 x &&& low32 (0-low32 x))-1)))).toNat =
      RuntimeUnary.count_ones 32
        (((x.toNat % 2^32 &&& RuntimeUnary.negate 32 (x.toNat % 2^32))+2^32-1)%2^32) := by
  rw [ctz32_expr, ctz32_core, BitVec.toNat_setWidth]

theorem ctz64_value (x : W) :
    (low32 (pop ((x &&& (0-x))+0xffffffffffffffff))).toNat =
      RuntimeUnary.count_ones 64 (((x.toNat &&& RuntimeUnary.negate 64 x.toNat)+2^64-1)%2^64) := by
  have expr : (x &&& (0-x))+0xffffffffffffffff = (x &&& -x)-1 := by
    rw [show (0xffffffffffffffff : W) = -1 from by decide +kernel]
    simp [BitVec.sub_eq_add_neg]
  rw [expr,pop_value,predecessor 64 (by decide)]
end ProcessorUnary
