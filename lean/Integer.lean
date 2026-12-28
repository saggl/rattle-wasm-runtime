-- SPDX-License-Identifier: Apache-2.0
namespace Integer

def eqb (x y : Nat) := x == y
def leb (x y : Nat) := decide (x ≤ y)
def ltb (x y : Nat) := decide (x < y)

private def bit_and (x y : Nat) := x &&& y
private def bit_or (x y : Nat) := x ||| y
private def bit_xor (x y : Nat) := x ^^^ y

-- Rattle core/specs/Numbers/Bits.antt, pinned in check.
private def rotate_right (width n amount : Nat) :=
  (n * 2 ^ (width - amount % width) + n / 2 ^ (amount % width)) % 2 ^ width

private def rotate_left (width n amount : Nat) :=
  rotate_right width n (width - amount % width)

def count_ones : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, x => x / 2^k % 2 + count_ones k x

private def log2 := Nat.log2

-- Begin AnTT equations
def constant_bits : List Nat → Nat
  | [] => 0
  | (byte :: rest) =>
    cond (ltb byte 64) byte
      (cond (ltb byte 128) ((byte + 2 ^ 64 - 128) % 2 ^ 64)
        (((constant_bits rest * 128) % 2 ^ 64 + (byte - 128)) % 2 ^ 64))

def compare (op x y sign : Nat) : Bool :=
    let slt := cond (leb sign x) (ltb y sign || ltb x y) (ltb y sign && ltb x y)
    let ne := cond (eqb x y) false true
    let ge := cond slt false true
    cond (eqb op 70) (eqb x y)
    (cond (eqb op 71) ne
    (cond (eqb op 72) slt
    (cond (eqb op 73) (ltb x y)
    (cond (eqb op 74) (ge && ne)
    (cond (eqb op 75) (ltb y x)
    (cond (eqb op 76) (slt || eqb x y)
    (cond (eqb op 77) (leb x y)
    (cond (eqb op 78) ge (leb y x)))))))))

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

def shift (bits sign op x y : Nat) : Nat :=
    let count := y % bits
    let power := 2 ^ (count % bits)
    let mask := 2 ^ bits - 1
    cond (eqb op 116) ((x * power) % 2 ^ bits)
      (cond (eqb op 119) (rotate_left bits x count)
        (cond (eqb op 120) (rotate_right bits x count)
          (cond (eqb op 117 && leb sign x) (mask - (mask - x) / power) (x / power))))

def count_bits (bits op x : Nat) : Nat :=
    cond (eqb op 103) (cond (eqb x 0) bits (bits - (log2 x + 1)))
      (cond (eqb op 104) (count_ones bits ((bit_and x (negate bits x) + 2 ^ bits - 1) % 2 ^ bits))
        (count_ones bits x))

def arithmetic (bits sign op x y : Nat) : Option Nat :=
    cond (eqb op 106) (some ((x + y) % 2 ^ bits))
    (cond (eqb op 107) (some ((x + 2 ^ bits - y) % 2 ^ bits))
    (cond (eqb op 108) (some ((x * y) % 2 ^ bits))
    (cond (leb op 112) (divide bits sign op x y)
    (cond (eqb op 113) (some (bit_and x y))
    (cond (eqb op 114) (some (bit_or x y))
    (cond (eqb op 115) (some (bit_xor x y))
      (some (shift bits sign op x y))))))))

def unary_integer (op x : Nat) : Option Nat :=
    cond (eqb op 69 || eqb op 80) (some (cond (eqb x 0) 1 0))
    (cond (leb 103 op && leb op 105) (some (count_bits 32 op (x % 2 ^ 32)))
    (cond (leb 121 op && leb op 123) (some (count_bits 64 (op - 18) x))
    (cond (eqb op 167) (some (x % 2 ^ 32))
    (cond (eqb op 172 && leb (2 ^ 31) x) (some ((x + (2 ^ 64 - 2 ^ 32)) % 2 ^ 64))
    (cond (eqb op 172 || eqb op 173) (some x) none)))))

def binary_integer (op x y : Nat) : Option Nat :=
    cond (leb 70 op && leb op 79) (some (cond (compare op x y (2 ^ 31)) 1 0))
    (cond (leb 81 op && leb op 90) (some (cond (compare (op - 11) x y (2 ^ 63)) 1 0))
    (cond (leb 106 op && leb op 120) (arithmetic 32 (2 ^ 31) op (x % 2 ^ 32) (y % 2 ^ 32))
    (cond (leb 124 op && leb op 138) (arithmetic 64 (2 ^ 63) (op - 18) x y) none)))
-- End AnTT equations

variable {n : Nat}
abbrev Word (n : Nat) := BitVec (n + 1)
def run (op : Nat) (x y : Word n) :=
  arithmetic (n + 1) (2 ^ n) op x.toNat y.toNat

theorem add (x y : Word n) : run 106 x y = some (x + y).toNat := by
  rw [BitVec.toNat_add]
  rfl

theorem sub (x y : Word n) : run 107 x y = some (x - y).toNat := by
  rw [BitVec.toNat_sub, Nat.add_comm _ x.toNat, ← Nat.add_sub_assoc (Nat.le_of_lt y.isLt)]
  rfl

theorem mul (x y : Word n) : run 108 x y = some (x * y).toNat := by
  rw [BitVec.toNat_mul]
  rfl

theorem divU (x y : Word n) :
    run 110 x y = if y.toNat = 0 then none else some (x / y).toNat := by
  simp [run, arithmetic, divide, eqb, leb, BitVec.toNat_udiv, cond_eq_if]

theorem remU (x y : Word n) :
    run 112 x y = if y.toNat = 0 then none else some (x % y).toNat := by
  simp [run, arithmetic, divide, eqb, leb, BitVec.toNat_umod, cond_eq_if]

private theorem magnitude (y : Word n) (h : 2 ^ n ≤ y.toNat) :
    negate (n + 1) y.toNat ≠ 0 := by
  have bound := y.isLt
  have pos : 0 < 2 ^ n := Nat.pow_pos (by decide)
  unfold negate
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem divS (x y : Word n) :
    run 109 x y =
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
    run 111 x y = if y.toNat = 0 then none else some (x.srem y).toNat := by
  by_cases zero : y.toNat = 0
  · simp [run, arithmetic, divide, eqb, leb, zero]
  by_cases negX : 2 ^ n ≤ x.toNat <;> by_cases negY : 2 ^ n ≤ y.toNat
  all_goals
    simp [run, arithmetic, divide, eqb, leb, cond_eq_if, zero,
      BitVec.srem, BitVec.msb_eq_decide, negX, negY]
    try rfl
  all_goals simp [magnitude y negY] <;> rfl

theorem bitAnd (x y : Word n) : run 113 x y = some (x &&& y).toNat := by
  rfl

theorem bitOr (x y : Word n) : run 114 x y = some (x ||| y).toNat := by
  rfl

theorem bitXor (x y : Word n) : run 115 x y = some (x ^^^ y).toNat := by
  rfl

theorem shl (x y : Word n) :
    run 116 x y = some (x <<< (y.toNat % (n + 1))).toNat := by
  simp [run, arithmetic, shift, eqb, leb, Nat.shiftLeft_eq]

theorem shrU (x y : Word n) :
    run 118 x y = some (x >>> (y.toNat % (n + 1))).toNat := by
  simp [run, arithmetic, shift, eqb, leb, Nat.shiftRight_eq_div_pow]

theorem shrS (x y : Word n) :
    run 117 x y = some (x.sshiftRight (y.toNat % (n + 1))).toNat := by
  cases h : x.msb
  · rw [BitVec.sshiftRight_eq_of_msb_false h]
    simp [BitVec.msb_eq_decide] at h
    simp [run, arithmetic, shift, eqb, leb, Nat.shiftRight_eq_div_pow, Nat.not_le.mpr h]
  · rw [BitVec.sshiftRight_eq_of_msb_true h]
    simp [BitVec.msb_eq_decide] at h
    simp [run, arithmetic, shift, eqb, leb, Nat.shiftRight_eq_div_pow, h]

-- The wrapped bits fit below the shifted part, so addition cannot carry.
private theorem join (x : BitVec w) (a b : Nat) (size : a + b = w) :
    (x.toNat * 2 ^ a + x.toNat / 2 ^ b) % 2 ^ w =
      (x <<< a ||| x >>> b).toNat := by
  have pow : 2 ^ w = 2 ^ a * 2 ^ b := by rw [← size, Nat.pow_add]
  have low : x.toNat / 2 ^ b < 2 ^ a := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← pow]
    exact x.isLt
  have high := Nat.mod_lt (2 ^ a * x.toNat) (Nat.pow_pos (a := 2) (n := w) (by decide))
  have small := Nat.lt_of_le_of_lt (Nat.div_le_self x.toNat (2 ^ b)) x.isLt
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mul_comm x.toNat, ← Nat.mod_add_mod]
  have split : 2 ^ a * x.toNat % 2 ^ w = 2 ^ a * (x.toNat % 2 ^ b) := by
    rw [pow, Nat.mul_mod_mul_left]
  rw [split] at high ⊢
  rw [Nat.mul_add_lt_is_or low, Nat.mod_eq_of_lt (Nat.or_lt_two_pow high small)]

theorem rotR (x y : Word n) :
    run 120 x y = some (x.rotateRight y.toNat).toNat := by
  simp [run, arithmetic, shift, eqb, leb, rotate_right]
  unfold BitVec.rotateRight BitVec.rotateRightAux
  rw [BitVec.or_comm]
  exact join x _ _ (Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt _ (Nat.succ_pos n))))

theorem rotL (x y : Word n) :
    run 119 x y = some (x.rotateLeft y.toNat).toNat := by
  simp [run, arithmetic, shift, eqb, leb, rotate_left, rotate_right]
  unfold BitVec.rotateLeft BitVec.rotateLeftAux
  have lt := Nat.mod_lt y.toNat (Nat.succ_pos n)
  by_cases zero : y.toNat % (n + 1) = 0
  · simp [zero, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt x.isLt, Nat.div_eq_of_lt x.isLt, Nat.add_mod, Nat.mul_mod_left]
  · rw [Nat.mod_eq_of_lt (show n + 1 - y.toNat % (n + 1) < n + 1 by omega),
      Nat.sub_sub_self (Nat.le_of_lt lt)]
    exact join x _ _ (Nat.add_sub_of_le (Nat.le_of_lt lt))

-- Connect both opcode ranges to the same fifteen operation theorems.
theorem i32 (op x y : Nat) (lo : 106 ≤ op) (hi : op ≤ 120) :
    binary_integer op x y =
      run op (BitVec.ofNat 32 x) (BitVec.ofNat 32 y) := by
  simp [binary_integer, leb, run, show ¬ op ≤ 79 by omega, show ¬ op ≤ 90 by omega,
    lo, hi]

theorem i64 (op : Nat) (x y : BitVec 64) (lo : 124 ≤ op) (hi : op ≤ 138) :
    binary_integer op x.toNat y.toNat = run (op - 18) x y := by
  simp [binary_integer, leb, run, show ¬ op ≤ 79 by omega, show ¬ op ≤ 90 by omega,
    show ¬ op ≤ 120 by omega, lo, hi]

-- Relations in Core opcode order, with the signed cases on two's
-- complement words and a one-word Boolean result.
def relation (k : Nat) (x y : BitVec w) : Bool :=
  match k with
  | 0 => x == y
  | 1 => x != y
  | 2 => x.slt y
  | 3 => x.ult y
  | 4 => y.slt x
  | 5 => y.ult x
  | 6 => x.sle y
  | 7 => x.ule y
  | 8 => y.sle x
  | _ => y.ule x

theorem compared (k : Nat) (x y : Word n) (bound : k < 10) :
    compare (70 + k) x.toNat y.toNat (2 ^ n) = relation k x y := by
  have bx := x.isLt
  have by' := y.isLt
  have eq : x = y ↔ x.toNat = y.toNat := ⟨fun h => h ▸ rfl, BitVec.eq_of_toNat_eq⟩
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
      k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    rw [Bool.eq_iff_iff]
    simp [compare, relation, eqb, leb, ltb, cond_eq_if, BitVec.slt, BitVec.sle,
      BitVec.ult, BitVec.ule, BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide,
      eq]
  all_goals split <;> split <;> omega

theorem relation32 (k : Nat) (x y : BitVec 32) (bound : k < 10) :
    binary_integer (70 + k) x.toNat y.toNat = some (cond (relation k x y) 1 0) := by
  rw [← compared (n := 31) _ _ _ bound]
  simp [binary_integer, leb, show 70 + k ≤ 79 by omega]

theorem relation64 (k : Nat) (x y : BitVec 64) (bound : k < 10) :
    binary_integer (81 + k) x.toNat y.toNat = some (cond (relation k x y) 1 0) := by
  rw [← compared (n := 63) _ _ _ bound]
  simp [binary_integer, leb, show ¬ 81 + k ≤ 79 by omega, show 81 + k ≤ 90 by omega, show 81 + k - 11 = 70 + k by omega]

end Integer
