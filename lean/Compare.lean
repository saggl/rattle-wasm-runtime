-- SPDX-License-Identifier: Apache-2.0
import Constant

namespace Compare
open List
abbrev Bytes := List (BitVec 8)

-- rattle_compare in the tested static PIE.
def code : List Nat :=
  [0x48, 0x83, 0xfa, 0x20, 0x0f, 0x83, 0xf6, 0x00, 0x00, 0x00, 0x48, 0x83,
   0xfa, 0x08, 0x0f, 0x82, 0x42, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x07, 0x48,
   0x8b, 0x0e, 0x48, 0x3b, 0xc1, 0x0f, 0x85, 0xa6, 0x00, 0x00, 0x00, 0x48,
   0x8d, 0x7f, 0x08, 0x48, 0x8d, 0x76, 0x08, 0x48, 0x8d, 0x52, 0xf8, 0x48,
   0x83, 0xfa, 0x09, 0x0f, 0x83, 0xd1, 0xff, 0xff, 0xff, 0x48, 0x03, 0xfa,
   0x48, 0x03, 0xf2, 0x48, 0x8b, 0x47, 0xf8, 0x48, 0x8b, 0x4e, 0xf8, 0x48,
   0x3b, 0xc1, 0x0f, 0x85, 0x79, 0x00, 0x00, 0x00, 0xb8, 0x00, 0x00, 0x00,
   0x00, 0xc3, 0x48, 0x83, 0xfa, 0x04, 0x0f, 0x82, 0x19, 0x00, 0x00, 0x00,
   0x8b, 0x07, 0x8b, 0x0e, 0x48, 0x3b, 0xc1, 0x0f, 0x85, 0x5c, 0x00, 0x00,
   0x00, 0x48, 0x8d, 0x7f, 0x04, 0x48, 0x8d, 0x76, 0x04, 0x48, 0x8d, 0x52,
   0xfc, 0x48, 0x83, 0xfa, 0x02, 0x0f, 0x82, 0x1b, 0x00, 0x00, 0x00, 0x0f,
   0xb7, 0x07, 0x0f, 0xb7, 0x0e, 0x48, 0x3b, 0xc1, 0x0f, 0x85, 0x37, 0x00,
   0x00, 0x00, 0x48, 0x8d, 0x7f, 0x02, 0x48, 0x8d, 0x76, 0x02, 0x48, 0x8d,
   0x52, 0xfe, 0x48, 0x83, 0xfa, 0x01, 0x0f, 0x82, 0x1b, 0x00, 0x00, 0x00,
   0x0f, 0xb6, 0x07, 0x0f, 0xb6, 0x0e, 0x48, 0x3b, 0xc1, 0x0f, 0x85, 0x12,
   0x00, 0x00, 0x00, 0x48, 0x8d, 0x7f, 0x01, 0x48, 0x8d, 0x76, 0x01, 0x48,
   0x8d, 0x52, 0xff, 0xb8, 0x00, 0x00, 0x00, 0x00, 0xc3, 0x48, 0x8b, 0xd1,
   0x48, 0x2b, 0xc8, 0xf3, 0x48, 0x0f, 0xbc, 0xc9, 0x48, 0xc1, 0xe9, 0x03,
   0x48, 0xc1, 0xe1, 0x03, 0x48, 0xd3, 0xe8, 0x48, 0xd3, 0xea, 0x0f, 0xb6,
   0xc0, 0x0f, 0xb6, 0xd2, 0x48, 0x8b, 0xca, 0x48, 0x3b, 0xc1, 0x0f, 0x95,
   0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0xc7, 0xc1, 0xff, 0xff, 0xff, 0xff, 0x48,
   0x0f, 0x42, 0xc1, 0xc3, 0x48, 0x81, 0xfa, 0xa0, 0x00, 0x00, 0x00, 0x0f,
   0x82, 0x88, 0x00, 0x00, 0x00, 0xc5, 0x7c, 0x10, 0x3f, 0xc4, 0x62, 0x05,
   0x29, 0x3e, 0xc4, 0xc1, 0x7d, 0x50, 0xc7, 0x48, 0x83, 0xf8, 0x0f, 0x0f,
   0x85, 0x6d, 0x00, 0x00, 0x00, 0xc5, 0x7c, 0x10, 0x7f, 0x20, 0xc4, 0x62,
   0x05, 0x29, 0x7e, 0x20, 0xc4, 0xc1, 0x7d, 0x50, 0xc7, 0x48, 0x83, 0xf8,
   0x0f, 0x0f, 0x85, 0x53, 0x00, 0x00, 0x00, 0xc5, 0x7c, 0x10, 0x7f, 0x40,
   0xc4, 0x62, 0x05, 0x29, 0x7e, 0x40, 0xc4, 0xc1, 0x7d, 0x50, 0xc7, 0x48,
   0x83, 0xf8, 0x0f, 0x0f, 0x85, 0x39, 0x00, 0x00, 0x00, 0xc5, 0x7c, 0x10,
   0x7f, 0x60, 0xc4, 0x62, 0x05, 0x29, 0x7e, 0x60, 0xc4, 0xc1, 0x7d, 0x50,
   0xc7, 0x48, 0x83, 0xf8, 0x0f, 0x0f, 0x85, 0x1f, 0x00, 0x00, 0x00, 0x48,
   0x8d, 0xbf, 0x80, 0x00, 0x00, 0x00, 0x48, 0x8d, 0xb6, 0x80, 0x00, 0x00,
   0x00, 0x48, 0x8d, 0x52, 0x80, 0x48, 0x81, 0xfa, 0xa0, 0x00, 0x00, 0x00,
   0x0f, 0x83, 0x7b, 0xff, 0xff, 0xff, 0xc5, 0xf8, 0x77, 0x48, 0x8b, 0x07,
   0x48, 0x3b, 0x06, 0x0f, 0x85, 0x69, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x47,
   0x08, 0x48, 0x3b, 0x46, 0x08, 0x0f, 0x85, 0x5b, 0xfe, 0xff, 0xff, 0x48,
   0x8b, 0x47, 0x10, 0x48, 0x3b, 0x46, 0x10, 0x0f, 0x85, 0x4d, 0xfe, 0xff,
   0xff, 0x48, 0x8b, 0x47, 0x18, 0x48, 0x3b, 0x46, 0x18, 0x0f, 0x85, 0x3f,
   0xfe, 0xff, 0xff, 0x48, 0x8d, 0x7f, 0x20, 0x48, 0x8d, 0x76, 0x20, 0x48,
   0x8d, 0x52, 0xe0, 0x48, 0x83, 0xfa, 0x20, 0x0f, 0x83, 0xb4, 0xff, 0xff,
   0xff, 0xe9, 0x24, 0xfe, 0xff, 0xff]

-- TZCNT on an n-bit operand. A zero operand consumes all n positions.
private def zeros (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if x % 2 = 0 then zeros (x/2) n + 1 else 0

private theorem trailing (x n : Nat) :
    zeros x n ≤ n ∧ ∀ i ≤ n, x % 2^i = 0 ↔ i ≤ zeros x n := by
  induction n generalizing x with
  | zero => simp [zeros, Nat.mod_one]
  | succ n ih =>
    obtain ⟨le, bits⟩ := ih (x/2)
    constructor
    · rw [zeros]; split <;> omega
    intro i hi
    cases i with
    | zero => simp [Nat.mod_one]
    | succ i =>
      specialize bits i (by omega)
      rw [zeros, Nat.pow_succ', Nat.mod_mul]
      split <;> omega

-- The low i bits of the wrapping subtraction vanish iff the
-- original registers agree below bit i.
private theorem low (x y i : Nat) (hx : x < 2^64) (hi : i ≤ 64) :
    (y + 2^64 - x) % 2^64 % 2^i = 0 ↔ x % 2^i = y % 2^i := by
  have div := Nat.pow_dvd_pow 2 hi
  rw [Nat.mod_mod_of_dvd _ div]
  have add : ((y+2^64-x) % 2^i + x % 2^i) % 2^i = y % 2^i := by
    rw [← Nat.add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod y,
      Nat.mod_eq_zero_of_dvd div, Nat.add_zero, Nat.mod_mod]
  have a := Nat.mod_lt (y+2^64-x) (Nat.pow_pos (a := 2) (n := i) (by decide))
  have b := Nat.mod_lt x (Nat.pow_pos (a := 2) (n := i) (by decide))
  by_cases small : (y+2^64-x) % 2^i + x % 2^i < 2^i
  · rw [Nat.mod_eq_of_lt small] at add; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at add; omega

-- SUB RCX,RAX; TZCNT; SHR/SHL by three. Compare the first
-- differing byte with SETNE and conditionally replace 1 with -1.
private def mismatch (x y : Nat) :=
  let k := (zeros ((y+2^64-x) % 2^64) 64 / 8 * 8) % 64
  let a := (x >>> k) % 256
  let b := (y >>> k) % 256
  if a < b then 2^64-1 else (decide (a ≠ b)).toNat

private theorem nonzero (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) (ne : x ≠ y) :
    mismatch x y % 2^32 ≠ 0 := by
  let z := zeros ((y+2^64-x) % 2^64) 64
  obtain ⟨le, h⟩ := trailing ((y+2^64-x) % 2^64) 64
  have agree (i : Nat) (hi : i ≤ 64) : x % 2^i = y % 2^i ↔ i ≤ z :=
    (low x y i hx hi).symm.trans (h i hi)
  have short : z < 64 := by
    have := agree 64 (by decide)
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
    omega
  let k := z / 8 * 8
  have first := (agree k (by unfold k; omega)).mpr (by unfold k; omega)
  have next := mt (agree (k+8) (by unfold k; omega)).mp (by unfold k; omega)
  rw [Nat.pow_add, Nat.mod_mul, Nat.mod_mul, first] at next
  have byte : x / 2^k % 256 ≠ y / 2^k % 256 := by
    intro eq
    change x / 2^k % 2^8 = y / 2^k % 2^8 at eq
    exact next (by rw [eq])
  simp only [mismatch]
  rw [Nat.mod_eq_of_lt (show k < 64 by unfold k; omega),
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  split
  · decide
  · rw [decide_eq_true byte]; decide

-- A zero-extended little-endian load from the current input slice.
def word : Bytes → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * word bs

private theorem fits (xs : Bytes) : word xs < 256^xs.length := by
  induction xs with
  | nil => decide
  | cons b bs ih =>
    have byte : b.toNat < 256 := b.isLt
    rw [word, length_cons, Nat.pow_succ']
    omega

theorem sameWord (xs ys : Bytes) (len : xs.length = ys.length) :
    word xs = word ys ↔ xs = ys := by
  refine ⟨?_, congrArg word⟩
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      intro eq
      rw [word, word] at eq
      have a : x.toNat < 256 := x.isLt
      have b : y.toNat < 256 := y.isLt
      have head : x = y := BitVec.eq_of_toNat_eq (by omega)
      rw [head, ih (ys := ys) (by simpa using len) (by omega)]

private def checkWord (xs ys : Bytes) (next : Nat) :=
  let a := word xs
  let b := word ys
  if a = b then next else mismatch a b

private theorem checked (xs ys : Bytes) (next : Nat) (len : xs.length = ys.length)
    (bound : xs.length ≤ 8) :
    checkWord xs ys next % 2^32 = 0 ↔ xs = ys ∧ next % 2^32 = 0 := by
  have limit (bs : Bytes) (h : bs.length ≤ 8) : word bs < 2^64 :=
    Nat.lt_of_lt_of_le (fits bs) (Nat.pow_le_pow_right (by decide : 256 > 0) h)
  simp only [checkWord]
  split
  · next eq => simp [(sameWord xs ys len).mp eq]
  · next ne =>
    simp [nonzero _ _ (limit xs bound) (limit ys (by omega)) ne, mt (sameWord xs ys len).mpr ne]

private theorem parts (xs ys : Bytes) (n : Nat) :
    (xs.take n = ys.take n ∧ xs.drop n = ys.drop n) ↔ xs = ys := by
  refine ⟨fun ⟨h,t⟩ => ?_, by rintro rfl; simp⟩
  exact (take_append_drop n xs).symm.trans (by rw [h, t, take_append_drop])

private def short (n : Nat) (next : Bytes → Bytes → Nat) (xs ys : Bytes) :=
  if xs.length < n then next xs ys
  else checkWord (xs.take n) (ys.take n) (next (xs.drop n) (ys.drop n))

private def Correct (f : Bytes → Bytes → Nat) (limit : Nat) :=
  ∀ xs ys : Bytes, xs.length = ys.length → xs.length < limit →
    (f xs ys % 2^32 = 0 ↔ xs = ys)

private theorem half (n : Nat) (next : Bytes → Bytes → Nat) (bound : n ≤ 8)
    (ok : Correct next n) : Correct (short n next) (2*n) := by
  intro xs ys len size
  rw [short]
  split
  · exact ok xs ys len (by assumption)
  · rw [checked _ _ _ (by simp [len]) (by simp; omega),
        ok _ _ (by simp [len]) (by simp; omega), parts]

private def small := short 4 (short 2 (short 1 (fun _ _ => 0)))

private theorem smallCorrect : Correct small 8 := by
  apply half 4 _ (by decide)
  apply half 2 _ (by decide)
  apply half 1 _ (by decide)
  intro xs ys len size
  have : xs = [] := eq_nil_of_length_eq_zero (by omega)
  have : ys = [] := eq_nil_of_length_eq_zero (by omega)
  simp_all

-- The final load ends at the original end, even if it overlaps
-- the previous word. RDX is the remaining size after advancing.
private def scalar : Nat → Bytes → Bytes → Nat
  | 0, _, _ => 0
  | fuel+1, xs, ys =>
    if xs.length < 8 then small xs ys else
      let left := xs.length - 8
      let next := if 9 ≤ left then scalar fuel (xs.drop 8) (ys.drop 8)
        else checkWord (xs.drop left) (ys.drop left) 0
      checkWord (xs.take 8) (ys.take 8) next

private theorem scalarCorrect (fuel : Nat) : Correct (scalar fuel) fuel := by
  induction fuel with
  | zero => intro xs ys len size; omega
  | succ fuel ih =>
    intro xs ys len size
    simp only [scalar]
    split
    · exact smallCorrect xs ys len (by assumption)
    rw [checked _ _ _ (by simp [len]) (by simp; omega)]
    split
    · rw [ih _ _ (by simp [len]) (by simp; omega), parts]
    · rw [checked _ _ _ (by simp [len]) (by simp; omega)]
      refine ⟨fun ⟨h,t,_⟩ => (parts xs ys (xs.length-8)).mp ⟨?_,t⟩, by rintro rfl; simp⟩
      have eq := congrArg (take (xs.length-8)) h
      simpa only [take_take, Nat.min_eq_left (show xs.length-8 ≤ 8 by omega)] using eq

-- VPCMPEQQ writes all ones or zero in each 64-bit lane.
-- VMOVMSKPD gathers the four high bits in increasing address order.
private def mask : Nat → Bytes → Bytes → Nat
  | 0, _, _ => 0
  | n+1, xs, ys =>
    let lane := if word (xs.take 8) = word (ys.take 8) then 2^64-1 else 0
    lane / 2^63 + 2 * mask n (xs.drop 8) (ys.drop 8)

private theorem fullMask (n : Nat) (xs ys : Bytes)
    (len : xs.length = ys.length) (size : xs.length = 8*n) :
    mask n xs ys = 2^n-1 ↔ xs = ys := by
  induction n generalizing xs ys with
  | zero =>
    rw [eq_nil_of_length_eq_zero (show xs.length = 0 by omega),
        eq_nil_of_length_eq_zero (show ys.length = 0 by omega)]
    decide
  | succ n ih =>
    have rest := ih (xs.drop 8) (ys.drop 8) (by simp [len]) (by simp; omega)
    have pos : 0 < 2^n := Nat.pow_pos (by decide)
    simp only [mask, sameWord _ _ (show (xs.take 8).length = (ys.take 8).length by simp [len])]
    rw [Nat.pow_succ' (n := n), ← parts xs ys 8, ← rest]
    generalize 2^n = target at pos ⊢
    split
    · next eq => rw [and_iff_right eq, show (2^64-1)/2^63 = 1 by decide]; omega
    · next ne =>
      simp only [ne, false_and, Nat.zero_div, Nat.zero_add, iff_false]
      intro eq
      have even := congrArg (· % 2) eq
      omega

private inductive UnitSize where
  | scalar | vector

private def width : UnitSize → Nat
  | .scalar => 8
  | .vector => 32

private def equal : UnitSize → Bytes → Bytes → Bool
  | .scalar, xs, ys => decide (word xs = word ys)
  | .vector, xs, ys => decide (mask 4 xs ys = 15)

private theorem equal_iff (u : UnitSize) (xs ys : Bytes)
    (len : xs.length = ys.length) (size : xs.length = width u) :
    equal u xs ys = true ↔ xs = ys := by
  cases u <;> rw [equal, decide_eq_true_eq]
  · exact sameWord xs ys len
  · exact fullMask 4 xs ys len size

-- Both fast loops test four adjacent units and fall back at the
-- original position on any mismatch.
private def group (u : UnitSize) : Nat → Bytes → Bytes → Bool
  | 0, _, _ => true
  | n+1, xs, ys =>
    equal u (xs.take (width u)) (ys.take (width u)) &&
      group u n (xs.drop (width u)) (ys.drop (width u))

private theorem group_iff (u : UnitSize) (n : Nat) (xs ys : Bytes)
    (len : xs.length = ys.length) (enough : width u * n ≤ xs.length) :
    group u n xs ys = true ↔ xs.take (width u * n) = ys.take (width u * n) := by
  induction n generalizing xs ys with
  | zero => simp [group]
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm (width u * n)] at enough ⊢
    rw [group, Bool.and_eq_true, equal_iff _ _ _ (by simp [len]) (by simp; omega),
      ih _ _ (by simp [len]) (by simp; omega), take_add, take_add]
    refine ⟨fun ⟨a,b⟩ => by rw [a,b], fun eq => append_inj eq (by simp [len])⟩

private def threshold : UnitSize → Nat
  | .scalar => 32
  | .vector => 160

private def skip (u : UnitSize) (fallback : Bytes → Bytes → Nat) : Nat → Bytes → Bytes → Nat
  | 0, _, _ => 0
  | fuel+1, xs, ys =>
    if threshold u ≤ xs.length ∧ group u 4 xs ys then
      skip u fallback fuel (xs.drop (width u*4)) (ys.drop (width u*4))
    else fallback xs ys

private theorem skipped (u : UnitSize) (fallback : Bytes → Bytes → Nat) (fuel : Nat)
    (ok : Correct fallback fuel) : Correct (skip u fallback fuel) fuel := by
  induction fuel with
  | zero => intro xs ys len size; omega
  | succ fuel ih =>
    intro xs ys len size
    rw [skip]
    split
    · next hit =>
      have bounds : 0 < width u * 4 ∧ width u * 4 ≤ threshold u := by cases u <;> decide
      have head := (group_iff u 4 xs ys len (by omega)).mp hit.2
      have smaller : Correct fallback fuel :=
        fun a b eq lt => ok a b eq (by omega)
      rw [ih smaller _ _ (by simp [len]) (by simp; omega), ← parts xs ys (width u * 4)]
      simp [head]
    · exact ok xs ys len size

private def compareBytes (xs ys : Bytes) :=
  let fuel := xs.length+1
  skip .vector (skip .scalar (scalar fuel) fuel) fuel xs ys

private theorem compared (xs ys : Bytes) (len : xs.length = ys.length) :
    compareBytes xs ys % 2^32 = 0 ↔ xs = ys :=
  skipped _ _ _ (skipped _ _ _ (scalarCorrect _)) xs ys len (by omega)

-- Assemble the restricted blocks above. Addresses are relative to the
-- symbol. Every label checks the actual position of a branch target.
private inductive Part where
  | atPC (pos : Nat)
  | bytes (bs : List Nat)
  | rel (op : List Nat) (target : Nat)

private def dword (x : Nat) :=
  [x % 256, x / 256 % 256, x / 65536 % 256, x / 16777216 % 256]

private def assemble (pc : Nat) : List Part → Option (List Nat)
  | [] => some []
  | .atPC pos :: rest => if pos = pc then assemble pc rest else none
  | .bytes bs :: rest => (bs ++ ·) <$> assemble (pc+bs.length) rest
  | .rel op target :: rest =>
    let next := pc + op.length + 4
    (op ++ dword (target + 2^32 - next) ++ ·) <$> assemble next rest

private def limit (n : Nat) : Part :=
  if n < 128 then .bytes [0x48,0x83,0xfa,n] else .bytes ([0x48,0x81,0xfa] ++ dword n)

-- LEA increments both pointers and subtracts the stride from RDX.
private def advance (n : Nat) : Part :=
  let pointers := if n < 128 then [0x48,0x8d,0x7f,n,0x48,0x8d,0x76,n]
    else [0x48,0x8d,0xbf] ++ dword n ++ [0x48,0x8d,0xb6] ++ dword n
  .bytes (pointers ++ [0x48,0x8d,0x52,256-n])

private def jne (target : Nat) := Part.rel [0x0f,0x85] target
private def jb (target : Nat) := Part.rel [0x0f,0x82] target
private def jae (target : Nat) := Part.rel [0x0f,0x83] target
private def zero := Part.bytes [0xb8,0,0,0,0,0xc3]

private def shortCode (n next : Nat) : List Part :=
  let mov := match n with
    | 4 => [0x8b]
    | 2 => [0x0f,0xb7]
    | _ => [0x0f,0xb6]
  [limit n, jb next, .bytes (mov ++ [7] ++ mov ++ [0x0e,0x48,0x3b,0xc1]),
   jne 201, advance n, .atPC next]

private def testUnit (u : UnitSize) (i : Nat) : List Part :=
  let off := width u * i
  let addr (r : Nat) := if off = 0 then [r] else [r+0x40,off]
  match u with
  | .scalar =>
    [.bytes ([0x48,0x8b] ++ addr 7 ++ [0x48,0x3b] ++ addr 6), jne 10]
  | .vector =>
    [.bytes ([0xc5,0x7c,0x10] ++ addr 0x3f ++ [0xc4,0x62,5,0x29] ++ addr 0x3e ++
      [0xc4,0xc1,0x7d,0x50,0xc7,0x48,0x83,0xf8,15]), jne 402]

private def loopCode (u : UnitSize) (entry : Nat) : List Part :=
  [.atPC entry] ++ (range 4).flatMap (testUnit u) ++
    [advance (width u * 4), limit (threshold u), jae entry]

private def blocks : List Part :=
  [limit (threshold .scalar), jae 256,
   .atPC 10, limit 8, jb 86,
   .bytes [0x48,0x8b,7,0x48,0x8b,0x0e,0x48,0x3b,0xc1], jne 201,
   advance 8, limit 9, jae 10,
   -- ADD RDI,RDX; ADD RSI,RDX; load at each end minus eight.
   .bytes [0x48,3,0xfa,0x48,3,0xf2,0x48,0x8b,0x47,0xf8,0x48,0x8b,0x4e,0xf8,0x48,0x3b,0xc1],
   jne 201, zero, .atPC 86] ++
  shortCode 4 121 ++ shortCode 2 158 ++ shortCode 1 195 ++
  [zero, .atPC 201,
   -- Save RCX in RDX before subtracting RAX. The shift count in
   -- CL is rounded down to a byte boundary before the two MOVZXs.
   .bytes [0x48,0x8b,0xd1,0x48,0x2b,0xc8,0xf3,0x48,0x0f,0xbc,0xc9,
     0x48,0xc1,0xe9,3,0x48,0xc1,0xe1,3,0x48,0xd3,0xe8,0x48,0xd3,0xea,
     0x0f,0xb6,0xc0,0x0f,0xb6,0xd2,0x48,0x8b,0xca,0x48,0x3b,0xc1,
     0x0f,0x95,0xc0,0x0f,0xb6,0xc0,0x48,0xc7,0xc1,255,255,255,255,
     0x48,0x0f,0x42,0xc1,0xc3],
   .atPC 256, limit (threshold .vector), jb 405] ++
  loopCode .vector 269 ++ [.atPC 402, .bytes [0xc5,0xf8,0x77]] ++
  loopCode .scalar 405 ++ [.rel [0xe9] 10]

set_option maxRecDepth 8192 in
private theorem encoded : assemble 0 blocks = some code := by decide

-- Only the two input slices are observable in this model. Reading
-- them up front abstracts over the order of loads and early exits.
def run (mem : Constant.Memory) (p q n : Nat) : Option Nat := do
  guard (assemble 0 blocks = some code)
  guard (p+n < 2^64 ∧ q+n < 2^64)
  let xs ← Constant.readBytes mem p n
  let ys ← Constant.readBytes mem q n
  return compareBytes xs ys

def bytes (mem : Constant.Memory) (ptr : Nat) (name : List Nat) :=
  ptr + name.length < 2^64 ∧
  ∃ xs, Constant.slice mem ptr xs ∧ xs.map BitVec.toNat = name

theorem mapped (xs ys : Bytes) :
    xs = ys ↔ xs.map BitVec.toNat = ys.map BitVec.toNat := by
  refine ⟨congrArg (map BitVec.toNat), fun eq => ?_⟩
  have := congrArg (map (BitVec.ofNat 8)) eq
  simpa [List.map_map, Function.comp_def] using this

theorem result (mem : Constant.Memory) (p q : Nat) (xs ys : List Nat)
    (left : bytes mem p xs) (right : bytes mem q ys) (len : xs.length = ys.length) :
    ∃ r, run mem p q xs.length = some r ∧ (r % 2^32 = 0 ↔ xs = ys) := by
  obtain ⟨px, a, ax, rfl⟩ := left
  obtain ⟨qy, b, bys, rfl⟩ := right
  simp only [length_map] at px qy len ⊢
  refine ⟨compareBytes a b, ?_, ?_⟩
  · have y := Constant.readable _ _ _ bys
    rw [← len] at y qy
    simp only [run, guard, encoded, px, qy, and_self, if_true, pure_bind,
      Constant.readable _ _ _ ax, y, Option.bind_eq_bind, Option.some_bind]
    rfl
  · rw [compared a b len]
    exact mapped a b

end Compare
