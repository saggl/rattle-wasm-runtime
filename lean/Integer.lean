-- SPDX-License-Identifier: Apache-2.0
namespace Integer

private def eqb (x y : Nat) := x == y
private def leb (x y : Nat) := decide (x ≤ y)
private def ltb (x y : Nat) := decide (x < y)

private def bit_and (x y : Nat) := x &&& y
private def bit_or (x y : Nat) := x ||| y
private def bit_xor (x y : Nat) := x ^^^ y

-- Arithmetic reaches neither comparisons nor shifts. Leave both arbitrary.
variable (compare : Nat → Nat → Nat → Nat → Bool)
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

def binary_integer (op x y : Nat) : Option Nat :=
    cond (leb 70 op && leb op 79) (some (cond (compare op x y (2 ^ 31)) 1 0))
    (cond (leb 81 op && leb op 90) (some (cond (compare (op - 11) x y (2 ^ 63)) 1 0))
    (cond (leb 106 op && leb op 120) (arithmetic shift 32 (2 ^ 31) op (x % 2 ^ 32) (y % 2 ^ 32))
    (cond (leb 124 op && leb op 138) (arithmetic shift 64 (2 ^ 63) (op - 18) x y) none)))

variable {n : Nat}
abbrev Word (n : Nat) := BitVec (n + 1)
def run (op : Nat) (x y : Word n) :=
  arithmetic shift (n + 1) (2 ^ n) op x.toNat y.toNat

theorem add (x y : Word n) : run shift 106 x y = some (x + y).toNat := by
  rw [BitVec.toNat_add]
  rfl

theorem sub (x y : Word n) : run shift 107 x y = some (x - y).toNat := by
  rw [BitVec.toNat_sub, Nat.add_comm _ x.toNat, ← Nat.add_sub_assoc (Nat.le_of_lt y.isLt)]
  rfl

theorem mul (x y : Word n) : run shift 108 x y = some (x * y).toNat := by
  rw [BitVec.toNat_mul]
  rfl

theorem divU (x y : Word n) :
    run shift 110 x y = if y.toNat = 0 then none else some (x / y).toNat := by
  simp [run, arithmetic, divide, eqb, leb, BitVec.toNat_udiv, cond_eq_if]

theorem remU (x y : Word n) :
    run shift 112 x y = if y.toNat = 0 then none else some (x % y).toNat := by
  simp [run, arithmetic, divide, eqb, leb, BitVec.toNat_umod, cond_eq_if]

private theorem magnitude (y : Word n) (h : 2 ^ n ≤ y.toNat) :
    negate (n + 1) y.toNat ≠ 0 := by
  have bound := y.isLt
  have pos : 0 < 2 ^ n := Nat.pow_pos (by decide)
  unfold negate
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem divS (x y : Word n) :
    run shift 109 x y =
      if y.toNat = 0 ∨ (x.toNat = 2 ^ n ∧ y.toNat = 2 ^ (n + 1) - 1) then none
      else some (x.sdiv y).toNat := by
  by_cases zero : y.toNat = 0
  · simp [run, arithmetic, divide, eqb, leb, zero]
  by_cases negX : 2 ^ n ≤ x.toNat <;> by_cases negY : 2 ^ n ≤ y.toNat
  all_goals
    simp [run, arithmetic, divide, eqb, leb, ltb, cond_eq_if, zero,
      BitVec.sdiv, BitVec.msb_eq_decide, negX, negY, ← Nat.not_le]
    try rfl
  all_goals simp [magnitude y negY] <;> rfl

theorem remS (x y : Word n) :
    run shift 111 x y = if y.toNat = 0 then none else some (x.srem y).toNat := by
  by_cases zero : y.toNat = 0
  · simp [run, arithmetic, divide, eqb, leb, zero]
  by_cases negX : 2 ^ n ≤ x.toNat <;> by_cases negY : 2 ^ n ≤ y.toNat
  all_goals
    simp [run, arithmetic, divide, eqb, leb, cond_eq_if, zero,
      BitVec.srem, BitVec.msb_eq_decide, negX, negY]
    try rfl
  all_goals simp [magnitude y negY] <;> rfl

theorem bitAnd (x y : Word n) : run shift 113 x y = some (x &&& y).toNat := by
  rfl

theorem bitOr (x y : Word n) : run shift 114 x y = some (x ||| y).toNat := by
  rfl

theorem bitXor (x y : Word n) : run shift 115 x y = some (x ^^^ y).toNat := by
  rfl

-- Connect both opcode ranges to the same ten operation theorems.
theorem i32 (op x y : Nat) (lo : 106 ≤ op) (hi : op ≤ 115) :
    binary_integer compare shift op x y =
      run shift op (BitVec.ofNat 32 x) (BitVec.ofNat 32 y) := by
  simp [binary_integer, leb, run, show ¬ op ≤ 79 by omega, show ¬ op ≤ 90 by omega,
    lo, show op ≤ 120 by omega]

theorem i64 (op : Nat) (x y : BitVec 64) (lo : 124 ≤ op) (hi : op ≤ 133) :
    binary_integer compare shift op x.toNat y.toNat = run shift (op - 18) x y := by
  simp [binary_integer, leb, run, show ¬ op ≤ 79 by omega, show ¬ op ≤ 90 by omega,
    show ¬ op ≤ 120 by omega, lo, show op ≤ 138 by omega]

end Integer
