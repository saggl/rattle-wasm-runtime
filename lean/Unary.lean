-- SPDX-License-Identifier: Apache-2.0
import Division

namespace Unary
open Division

-- The complete leaf routine wasm::integer::unary.
def code : List Nat :=
  [0x40, 0x0f, 0xb6, 0xd7, 0x40, 0x80, 0xff, 0x45, 0x74, 0x06, 0x40, 0x80,
   0xff, 0x50, 0x75, 0x14, 0x48, 0x85, 0xf6, 0xb9, 0x00, 0x00, 0x00, 0x00,
   0x0f, 0x94, 0xc1, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xd1, 0xc3,
   0x40, 0x80, 0xff, 0x67, 0x72, 0x48, 0x40, 0x80, 0xff, 0x69, 0x77, 0x42,
   0x8b, 0xce, 0x83, 0xe1, 0xff, 0x40, 0x80, 0xff, 0x67, 0x75, 0x0a, 0xf3,
   0x44, 0x0f, 0xbd, 0xc1, 0x45, 0x8b, 0xc0, 0xeb, 0x24, 0x40, 0x80, 0xff,
   0x68, 0x75, 0x17, 0x45, 0x33, 0xc9, 0x44, 0x2b, 0xc9, 0x44, 0x23, 0xc9,
   0x41, 0x83, 0xe9, 0x01, 0xf3, 0x45, 0x0f, 0xb8, 0xc9, 0x45, 0x8b, 0xc1,
   0xeb, 0x07, 0xf3, 0x0f, 0xb8, 0xc9, 0x44, 0x8b, 0xc1, 0xb8, 0x01, 0x00,
   0x00, 0x00, 0x49, 0x8b, 0xd0, 0xc3, 0x40, 0x80, 0xff, 0x79, 0x72, 0x43,
   0x40, 0x80, 0xff, 0x7b, 0x77, 0x3d, 0x8b, 0xca, 0x83, 0xe9, 0x12, 0x83,
   0xf9, 0x67, 0x75, 0x09, 0xf3, 0x48, 0x0f, 0xbd, 0xfe, 0x8b, 0xff, 0xeb,
   0x21, 0x83, 0xf9, 0x68, 0x75, 0x15, 0x33, 0xc9, 0x48, 0x2b, 0xce, 0x48,
   0x23, 0xce, 0x48, 0x8d, 0x49, 0xff, 0xf3, 0x48, 0x0f, 0xb8, 0xc9, 0x8b,
   0xf9, 0xeb, 0x07, 0xf3, 0x48, 0x0f, 0xb8, 0xce, 0x8b, 0xf9, 0xb8, 0x01,
   0x00, 0x00, 0x00, 0x48, 0x8b, 0xd7, 0xc3, 0x81, 0xfa, 0xa7, 0x00, 0x00,
   0x00, 0x75, 0x0e, 0x8b, 0xce, 0x83, 0xe1, 0xff, 0xb8, 0x01, 0x00, 0x00,
   0x00, 0x48, 0x8b, 0xd1, 0xc3, 0x81, 0xfa, 0xac, 0x00, 0x00, 0x00, 0x75,
   0x21, 0x41, 0xbb, 0x00, 0x00, 0x00, 0x80, 0x49, 0x3b, 0xf3, 0x72, 0x16,
   0x48, 0xb9, 0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x48, 0x03,
   0xce, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xd1, 0xc3, 0x81, 0xfa,
   0xac, 0x00, 0x00, 0x00, 0x74, 0x08, 0x81, 0xfa, 0xad, 0x00, 0x00, 0x00,
   0x75, 0x09, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xd6, 0xc3, 0x33,
   0xc0, 0xc3]

-- Both instructions inspect bits of the source operand. LZCNT
-- stops at the first one from the high end. POPCNT adds every bit.
private def lzcnt (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if x.testBit n then 0 else lzcnt x n + 1

private def popcnt (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (x.testBit n).toNat + popcnt x n

private theorem leading (x n : Nat) (bound : x < 2 ^ n) :
    lzcnt x n = if x = 0 then n else n - (x.log2 + 1) := by
  induction n with
  | zero => simp [lzcnt]
  | succ n ih =>
    rw [lzcnt]
    by_cases small : x < 2^n
    · rw [Nat.testBit_lt_two_pow small, ih small]
      by_cases zero : x = 0
      · simp [zero]
      · have := (Nat.log2_lt zero).2 small
        simp [zero]; omega
    · have zero : x ≠ 0 := by have : 0 < 2^n := Nat.pow_pos (by decide); omega
      have lo := (Nat.le_log2 zero).2 (Nat.le_of_not_lt small)
      have top : x / 2^n = 1 := by
        apply Nat.div_eq_of_lt_le
        · simpa using Nat.le_of_not_lt small
        · rw [Nat.pow_succ] at bound
          omega
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, top, zero]
      omega

private theorem population (x n : Nat) :
    popcnt x n = Integer.count_ones n x ∧ popcnt x n ≤ n := by
  induction n with
  | zero => simp [popcnt, Integer.count_ones]
  | succ n ih =>
    simp only [popcnt, Integer.count_ones, Nat.testBit, Nat.one_and_eq_mod_two,
      Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ n) with bit|bit <;> simp [bit, ih.1] <;> omega

-- For CTZ the code executes XOR, SUB, AND and a wrapping decrement
-- before POPCNT. LEA implements the decrement in the wide routine.
private def count (w : Width) (op : Nat) (x : BitVec w.bits) :=
  let n := if op = 103 then lzcnt x.toNat w.bits else
    if op = 104 then popcnt ((-x &&& x) - 1).toNat w.bits else popcnt x.toNat w.bits
  n % 2^32

private theorem predecessor (w : Width) (x : BitVec w.bits) :
    ((-x &&& x) - 1).toNat =
      ((x.toNat &&& Integer.negate w.bits x.toNat) + 2^w.bits - 1) % 2^w.bits := by
  have one : (1 : BitVec w.bits).toNat = 1 := by cases w <;> decide
  have pos : 0 < 2 ^ w.bits := Nat.pow_pos (by decide)
  rw [BitVec.toNat_sub, one, BitVec.toNat_and, BitVec.toNat_neg, Nat.and_comm]
  unfold Integer.negate
  congr 1
  omega

private theorem counts (w : Width) (op : Nat) (x : BitVec w.bits) :
    count w op x = Integer.count_bits w.bits op x.toNat := by
  have fit : w.bits < 2^32 := by cases w <;> decide
  have pop (y : Nat) :
      popcnt y w.bits % 2^32 = Integer.count_ones w.bits y := by
    obtain ⟨eq, bound⟩ := population y w.bits
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bound fit), eq]
  by_cases a : op = 103
  · have size : lzcnt x.toNat w.bits ≤ w.bits := by
      rw [leading _ _ x.isLt]; split <;> omega
    rw [count, if_pos a, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt size fit), leading _ _ x.isLt]
    simp [a, Integer.count_bits, Integer.eqb, cond_eq_if]
    rfl
  by_cases b : op = 104
  · rw [count, if_neg a, if_pos b, pop, predecessor, b]
    rfl
  · rw [count, if_neg a, if_neg b, pop]
    simp [Integer.count_bits, Integer.eqb, cond_eq_if, a, b]

-- Each case has a terminal block ending in RET. The next case follows
-- immediately. Short conditional branches skip to its first byte.
private inductive Case where
  | zero
  | bits (w : Width)
  | wrap
  | extend
  | pass

private def cases := [Case.zero, .bits .dword, .bits .qword, .wrap, .extend, .pass]

private def dil (imm : Nat) := [0x40,0x80,0xff,imm]
private def edx (imm : Nat) := [0x81,0xfa,imm,0,0,0]
private def success (rex reg : Nat) := [0xb8,1,0,0,0,rex,0x8b,reg,0xc3]

-- Both counting paths branch to a shared tag and return sequence.
-- The wide path first copies EDX to ECX and subtracts 18. All counts
-- pass through a 32-bit register before reaching RDX.
private def countCode (w : Width) :=
  let init := w.select [0x8b,0xce,0x83,0xe1,0xff] [0x8b,0xca,0x83,0xe9,18]
  let cmp := w.select dil (fun imm => [0x83,0xf9,imm])
  let clz := w.select [0xf3,0x44,0x0f,0xbd,0xc1,0x45,0x8b,0xc0]
    [0xf3,0x48,0x0f,0xbd,0xfe,0x8b,0xff]
  let ctz := w.select
    [0x45,0x33,0xc9,0x44,0x2b,0xc9,0x44,0x23,0xc9,0x41,0x83,0xe9,1,
     0xf3,0x45,0x0f,0xb8,0xc9,0x45,0x8b,0xc1]
    [0x33,0xc9,0x48,0x2b,0xce,0x48,0x23,0xce,0x48,0x8d,0x49,0xff,
     0xf3,0x48,0x0f,0xb8,0xc9,0x8b,0xf9]
  let pop := w.select [0xf3,0x0f,0xb8,0xc9,0x44,0x8b,0xc1] [0xf3,0x48,0x0f,0xb8,0xce,0x8b,0xf9]
  let tail := cmp 104 ++ [0x75,ctz.length+2] ++ ctz ++ [0xeb,pop.length] ++ pop
  init ++ cmp 103 ++ [0x75,clz.length+2] ++ clz ++ [0xeb,tail.length] ++ tail ++
    w.select (success 0x49 0xd0) (success 0x48 0xd7)

private def either (a b body : List Nat) :=
  a ++ [0x74,b.length+2] ++ b ++ [0x75,body.length] ++ body

private def both (a b body : List Nat) (first second : Nat) :=
  a ++ [first,b.length+2+body.length] ++ b ++ [second,body.length] ++ body

private def emit : Case → List Nat
  | .zero =>
    -- TEST RSI,RSI followed by SETE into a cleared ECX.
    either (dil 69) (dil 80) ([0x48,0x85,0xf6,0xb9,0,0,0,0,0x0f,0x94,0xc1] ++ success 0x48 0xd1)
  | .bits w =>
    let base := w.select 103 121
    both (dil base) (dil (base+2)) (countCode w) 0x72 0x77
  | .wrap =>
    let body := [0x8b,0xce,0x83,0xe1,0xff] ++ success 0x48 0xd1
    edx 167 ++ [0x75,body.length] ++ body
  | .extend =>
    -- CMP RSI,R11 where R11D was loaded with 2^31. JB skips
    -- MOVABS RCX,0xffffffff00000000 and ADD RCX,RSI.
    both (edx 172) [0x41,0xbb,0,0,0,0x80,0x49,0x3b,0xf3]
      ([0x48,0xb9,0,0,0,0,0xff,0xff,0xff,0xff,0x48,0x03,0xce] ++ success 0x48 0xd1) 0x75 0x72
  | .pass => either (edx 172) (edx 173) (success 0x48 0xd6)

-- MOVZX EDX,DIL before the tests. XOR EAX,EAX and RET on failure.
-- All jumps are forwards within one case. Checking its total length
-- bounds every signed byte displacement it contains.
private def encoded :=
  code = [0x40,0x0f,0xb6,0xd7] ++ cases.flatMap emit ++ [0x33,0xc0,0xc3] ∧
  cases.all (fun c => (emit c).length < 128) = true

private instance : Decidable encoded := by unfold encoded; infer_instance

set_option maxRecDepth 4096 in
private theorem matched : encoded := by decide

private def execute (op : Nat) (x : BitVec 64) (c : Case) (rest : Option Nat) : Option Nat :=
  match c with
  | .zero => if op = 69 ∨ op = 80 then some (decide (x.toNat = 0)).toNat else rest
  | .bits w =>
    let base := w.select 103 121
    if base ≤ op ∧ op ≤ base+2 then
      some (count w (w.select op ((2^32 + op - 18) % 2^32)) (x.setWidth w.bits))
    else rest
  | .wrap => if op = 167 then some (x.setWidth 32).toNat else rest
  | .extend => if op = 172 ∧ 2^31 ≤ x.toNat then some (0xffffffff00000000#64 + x).toNat else rest
  | .pass => if op = 172 ∨ op = 173 then some x.toNat else rest

-- Outer none denotes an encoding mismatch. Inner none means RAX = 0,
-- and some v means RAX = 1 with RDX = v. No frame or memory accesses.
def run (rdi : Nat) (x : BitVec 64) : Option (Option Nat) :=
  if encoded then some (cases.foldr (execute (rdi % 256) x) none) else none

private theorem dispatch (op : Nat) (bound : op < 256) (x : BitVec 64) :
    cases.foldr (execute op x) none = Integer.unary_integer op x.toNat := by
  have normalized (lo : 121 ≤ op) : (2^32 + op - 18) % 2^32 = op - 18 := by omega
  have wide : x.toNat < 2 ^ 64 := x.isLt
  simp only [cases, List.foldr, execute, Width.select, counts, Width.bits,
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt wide, BitVec.toNat_add, BitVec.toNat_ofNat,
    Integer.unary_integer, Integer.eqb, Integer.leb, cond_eq_if, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  by_cases a : op = 69 ∨ op = 80
  · rw [if_pos a, if_pos a]
    by_cases zero : x.toNat = 0 <;> simp only [zero, decide_true, decide_false] <;> rfl
  rw [if_neg a, if_neg a]
  by_cases b : 103 ≤ op ∧ op ≤ 105
  · rw [if_pos b, if_pos b]
  rw [if_neg b, if_neg b]
  by_cases c : 121 ≤ op ∧ op ≤ 123
  · rw [if_pos c, if_pos c, normalized c.1]
  rw [if_neg c, if_neg c]
  by_cases d : op = 167
  · rw [if_pos d, if_pos d]
  rw [if_neg d, if_neg d]
  by_cases e : op = 172 ∧ 2^31 ≤ x.toNat
  · rw [if_pos e, if_pos e, Nat.add_comm _ x.toNat]
  rw [if_neg e, if_neg e]

theorem result (rdi : Nat) (x : BitVec 64) :
    run rdi x = some (Integer.unary_integer (rdi % 256) x.toNat) := by
  rw [run, if_pos matched, dispatch _ (Nat.mod_lt _ (by decide))]

end Unary
