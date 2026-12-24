-- SPDX-License-Identifier: Apache-2.0
namespace I32

private def eqb (x y : Nat) := x == y
private def leb (x y : Nat) := decide (x ≤ y)
private def ltb (x y : Nat) := decide (x < y)

private def bit_and (x y : Nat) := x &&& y
private def bit_or (x y : Nat) := x ||| y
private def bit_xor (x y : Nat) := x ^^^ y

-- The shift branch is outside opcodes 106–112. Leave it arbitrary.
variable (shift : Nat → Nat → Nat → Nat → Nat → Nat)

-- tests/lean_proof.py checks these definitions against specs/Integer.antt.
def negate (bits x : Nat) : Nat := (2 ^ bits - x) % 2 ^ bits

def divide (bits sign op x y : Nat) : Option Nat :=
    let a := cond (leb sign x) (negate bits x) x
    let b := cond (leb sign y) (negate bits y) y
    let opposite := (ltb x sign && leb sign y) || (leb sign x && ltb y sign)
    cond (eqb y 0) none
      (cond (eqb op 110) (some (x / y))
        (cond (eqb op 112) (some (x % y))
          (cond ((eqb op 109 && eqb x sign && eqb y (2 ^ bits - 1)) || eqb b 0) none
            (cond (eqb op 109)
              (some (cond opposite (negate bits (a / b)) (a / b)))
              (some (cond (leb sign x) (negate bits (a % b)) (a % b)))))))

def arithmetic (bits sign op x y : Nat) : Option Nat :=
    cond (eqb op 106) (some ((x + y) % 2 ^ bits))
    (cond (eqb op 107) (some ((x + 2 ^ bits - y) % 2 ^ bits))
    (cond (eqb op 108) (some ((x * y) % 2 ^ bits))
    (cond (leb op 112) (divide bits sign op x y)
    (cond (eqb op 113) (some (bit_and x y))
    (cond (eqb op 114) (some (bit_or x y))
    (cond (eqb op 115) (some (bit_xor x y))
      (some (shift bits sign op x y))))))))

abbrev Word := BitVec 32
def run (op : Nat) (x y : Word) :=
  arithmetic shift 32 (2 ^ 31) op x.toNat y.toNat

theorem add (x y : Word) : run shift 106 x y = some (x + y).toNat := by
  rw [BitVec.toNat_add]
  rfl

theorem sub (x y : Word) : run shift 107 x y = some (x - y).toNat := by
  rw [BitVec.toNat_sub, Nat.add_comm _ x.toNat, ← Nat.add_sub_assoc (Nat.le_of_lt y.isLt)]
  rfl

theorem mul (x y : Word) : run shift 108 x y = some (x * y).toNat := by
  rw [BitVec.toNat_mul]
  rfl

theorem divU (x y : Word) :
    run shift 110 x y = if y.toNat = 0 then none else some (x / y).toNat := by
  simp [run, arithmetic, divide, eqb, leb, BitVec.toNat_udiv, cond_eq_if]

theorem remU (x y : Word) :
    run shift 112 x y = if y.toNat = 0 then none else some (x % y).toNat := by
  simp [run, arithmetic, divide, eqb, leb, BitVec.toNat_umod, cond_eq_if]

private theorem magnitude (y : Word) (h : 2 ^ 31 ≤ y.toNat) :
    negate 32 y.toNat ≠ 0 := by
  have bound := y.isLt
  unfold negate
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem divS (x y : Word) :
    run shift 109 x y =
      if y.toNat = 0 ∨ (x.toNat = 2 ^ 31 ∧ y.toNat = 2 ^ 32 - 1) then none
      else some (x.sdiv y).toNat := by
  by_cases zero : y.toNat = 0
  · simp [run, arithmetic, divide, eqb, leb, zero]
  by_cases negX : 2 ^ 31 ≤ x.toNat <;> by_cases negY : 2 ^ 31 ≤ y.toNat
  all_goals
    simp [run, arithmetic, divide, eqb, leb, ltb, cond_eq_if, zero,
      BitVec.sdiv, BitVec.msb_eq_decide, negX, negY, ← Nat.not_le]
    try rfl
  all_goals simp [magnitude y negY] <;> rfl

theorem remS (x y : Word) :
    run shift 111 x y = if y.toNat = 0 then none else some (x.srem y).toNat := by
  by_cases zero : y.toNat = 0
  · simp [run, arithmetic, divide, eqb, leb, zero]
  by_cases negX : 2 ^ 31 ≤ x.toNat <;> by_cases negY : 2 ^ 31 ≤ y.toNat
  all_goals
    simp [run, arithmetic, divide, eqb, leb, cond_eq_if, zero,
      BitVec.srem, BitVec.msb_eq_decide, negX, negY]
    try rfl
  all_goals simp [magnitude y negY] <;> rfl

end I32
