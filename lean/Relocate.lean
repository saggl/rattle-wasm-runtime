-- SPDX-License-Identifier: Apache-2.0
namespace Relocate

-- The static PIE applies its own Elf64_Rela records inside _start.
-- These are virtual offsets from the load bias, including the loop PC.
def entry : Nat := 0x44778
def first : Nat := 0x1000
def stop : Nat := 0x2590
def code : List Nat :=
  [0x48, 0x8d, 0x1d, 0x81, 0xb8, 0xfb, 0xff, 0x48, 0x8d, 0x35, 0x7a, 0xc8,
   0xfb, 0xff, 0x48, 0x8d, 0x3d, 0x03, 0xde, 0xfb, 0xff, 0x48, 0x3b, 0xf7,
   0x0f, 0x84, 0x19, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x06, 0x48, 0x8b, 0x4e,
   0x10, 0x48, 0x03, 0xc3, 0x48, 0x03, 0xcb, 0x48, 0x89, 0x08, 0x48, 0x83,
   0xc6, 0x18, 0xe9, 0xde, 0xff, 0xff, 0xff]

-- Resolve a RIP-relative address including sign extension of disp32.
private def relative (pc a b c d : Nat) : Option Nat := do
  let next := pc + a + 256 * (b + 256 * (c + 256 * d))
  if d < 128 then return next
  guard (2^32 ≤ next)
  return next - 2^32

private structure Loop where
  bias : Nat
  beginAt : Nat
  endAt : Nat
  stride : Nat
  deriving DecidableEq

private def decode (bs : List Nat) : Option Loop := do
  -- LEA RBX, RSI and RDI from the three PC-relative addresses.
  let 0x48 :: 0x8d :: 0x1d :: a :: b :: c :: d :: rest := bs | none
  let bias ← relative (entry+7) a b c d
  let 0x48 :: 0x8d :: 0x35 :: a :: b :: c :: d :: rest := rest | none
  let beginAt ← relative (entry+14) a b c d
  let 0x48 :: 0x8d :: 0x3d :: a :: b :: c :: d :: rest := rest | none
  let endAt ← relative (entry+21) a b c d
  -- CMP RSI,RDI and JE to the instruction after the back edge.
  let 0x48 :: 0x3b :: 0xf7 :: 0x0f :: 0x84 :: a :: b :: c :: d :: rest := rest | none
  guard ((← relative 30 a b c d) = bs.length)
  -- Read [RSI] and [RSI+16], add RBX to each, write RCX at RAX.
  guard (rest.take 16 = [0x48, 0x8b, 6, 0x48, 0x8b, 0x4e, 16, 0x48, 3, 0xc3,
    0x48, 3, 0xcb, 0x48, 0x89, 8])
  -- ADD RSI,imm8 and JMP back to CMP.
  let [0x48, 0x83, 0xc6, k, 0xe9, a, b, c, d] := rest.drop 16 | none
  guard (k < 128 ∧ (← relative 55 a b c d) = 21)
  return ⟨bias, beginAt, endAt, k⟩

set_option maxRecDepth 4096
private theorem decoded : decode code = some ⟨0, first, stop, 24⟩ := by decide

abbrev Memory := Nat → BitVec 8

private def little (m : Memory) (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (m p).toNat + 256 * little m (p+1) n

def dword (m : Memory) (p : Nat) := little m p 4
def word (m : Memory) (p : Nat) := little m p 8

private theorem below (m : Memory) (p n : Nat) : little m p n < 256^n := by
  induction n generalizing p with
  | zero => simp [little]
  | succ n ih =>
    rw [little, Nat.pow_succ]
    have byte : (m p).toNat < 256 := (m p).isLt
    have := ih (p+1)
    omega

theorem dwordFits (m : Memory) (p : Nat) : dword m p < 2^32 := below m p 4
theorem wordFits (m : Memory) (p : Nat) : word m p < 2^64 := below m p 8

private def store (m : Memory) (p value : Nat) : Memory :=
  fun i => if p ≤ i ∧ i < p + 8 then BitVec.ofNat 8 (value / 256^(i-p)) else m i

private theorem sameBytes {m original : Memory} (p q n : Nat)
    (same : ∀ i, i < n → m (p+i) = original (q+i)) :
    little m p n = little original q n := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    rw [little,little,show m p = original q from same 0 (Nat.zero_lt_succ n),ih (p+1) (q+1)]
    intro i hi
    simpa only [Nat.add_assoc,Nat.add_comm 1 i] using same (i+1) (by omega)

theorem wordAt {m original : Memory} (p q : Nat)
    (same : ∀ i, i < 8 → m (p+i) = original (q+i)) :
    word m p = word original q := sameBytes _ _ _ same

theorem wordBefore {m original : Memory} {bound : Nat}
    (same : ∀ i, i < bound → m i = original i) (p : Nat) (room : p + 8 ≤ bound) :
    word m p = word original p := wordAt _ _ (fun i hi => same _ (by omega))

def unchanged (m original : Memory) (base lo hi : Nat) :=
  ∀ i, i < base+lo ∨ base+hi ≤ i → m i = original i

-- Contiguous machine words use the same little-endian writes as
-- the startup relocations. The word at p is the first in the list.
def writeWords (m : Memory) (p : Nat) : List Nat → Memory
  | [] => m
  | x :: xs => writeWords (store m p x) (p+8) xs

def contains (m : Memory) (p : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => word m p = x ∧ contains m (p+8) xs

private theorem readBytes (m : Memory) (p x n : Nat)
    (bound : x < 256^n)
    (bytes : ∀ i, i < n → (m (p+i)).toNat = x / 256^i % 256) :
    little m p n = x := by
  induction n generalizing p x with
  | zero => simp [little] at *; omega
  | succ n ih =>
    have head := bytes 0 (by omega)
    simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one] at head
    have tail : x/256 < 256^n := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 256)]
      exact Nat.pow_succ 256 n ▸ bound
    rw [little, head, ih (p+1) (x/256) tail, Nat.mod_add_div]
    intro i hi
    rw [show p+1+i = p+(i+1) by omega, bytes _ (by omega), Nat.div_div_eq_div_mul, Nat.pow_succ']

private theorem stored (m : Memory) (p x : Nat) (fits : x < 2^64) :
    word (store m p x) p = x := by
  apply readBytes _ _ _ _ fits
  intro i hi
  simp [store, show p+i < p+8 by omega, BitVec.toNat_ofNat, Nat.add_sub_cancel_left]

theorem written (m : Memory) (p : Nat) (xs : List Nat) (fits : ∀ x ∈ xs, x < 2^64) :
    contains (writeWords m p xs) p xs ∧
    unchanged (writeWords m p xs) m p 0 (8*xs.length) := by
  induction xs generalizing m p with
  | nil => exact ⟨True.intro,fun _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨bound,rest⟩ := List.forall_mem_cons.mp fits
    obtain ⟨tail,outside⟩ := ih (store m p x) (p+8) rest
    refine ⟨⟨?_,tail⟩,?_⟩
    · have kept : ∀ i, i < p+8 → writeWords (store m p x) (p+8) xs i = store m p x i :=
        fun i h => outside i (.inl h)
      exact (wordBefore kept p (by omega)).trans (stored m p x bound)
    · intro i h
      rw [List.length_cons] at h
      rw [writeWords, outside i (by omega), store, if_neg (by omega)]

-- The branch is controlled by the live pointer. The bound only
-- limits the number of back edges, it cannot force a successful exit.
private def loop (base endAt stride : Nat) : Nat → Nat → Memory → Option Memory
  | 0, pos, m => if pos = endAt then some m else none
  | n+1, pos, m =>
    if pos = endAt then some m else
    let dest := (base + word m pos) % 2^64
    let value := (base + word m (pos+16)) % 2^64
    loop base endAt stride n ((pos+stride) % 2^64) (store m dest value)

def run (bs : List Nat) (base count : Nat) (m : Memory) : Option Memory := do
  let l ← decode bs
  loop ((base+l.bias) % 2^64) ((base+l.endAt) % 2^64) l.stride count
    ((base+l.beginAt) % 2^64) m

-- The input rows are offsets and addends in the original, unmodified
-- table. Each destination is in the writable segment [lo, hi).
def table (m : Memory) (lo hi : Nat) : Nat → List (Nat × Nat) → Prop
  | _, [] => True
  | pos, (dest, addend) :: tail =>
    word m pos = dest ∧ word m (pos+8) = 8 ∧ word m (pos+16) = addend ∧
    lo ≤ dest ∧ dest+8 ≤ hi ∧ addend < hi ∧ table m lo hi (pos+24) tail

def applyRows (base : Nat) (m : Memory) (rows : List (Nat × Nat)) :=
  rows.foldl (fun mem row => store mem (base + row.1) (base + row.2)) m

private theorem execute (original m : Memory) (base pos endAt lo hi : Nat)
    (rows : List (Nat × Nat)) (valid : table original lo hi pos rows)
    (length : pos + 24 * rows.length = endAt)
    (separate : endAt ≤ base + lo) (fits : base + hi ≤ 2^64)
    (same : unchanged m original base lo hi) :
    loop base endAt 24 rows.length pos m = some (applyRows base m rows) ∧
    unchanged (applyRows base m rows) original base lo hi := by
  induction rows generalizing pos m with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at length
    subst pos
    exact ⟨by simp [loop, applyRows], same⟩
  | cons row rest ih =>
    obtain ⟨dest, addend⟩ := row
    obtain ⟨dst, _, src, below, above, address, tail⟩ := valid
    simp only [List.length_cons] at length
    have read : ∀ i, i < base+lo → m i = original i := fun i h => same i (.inl h)
    have d : word m pos = dest :=
      (wordBefore read pos (by omega)).trans dst
    have a : word m (pos+16) = addend :=
      (wordBefore read (pos+16) (by omega)).trans src
    let next := store m (base+dest) (base+addend)
    have kept : unchanged next original base lo hi := by
      intro i outside
      unfold next store
      rw [if_neg (by omega), same _ outside]
    have step := ih next (pos+24) tail (by omega) kept
    have advance : pos+24 < 2^64 := by omega
    rw [List.length_cons, loop, if_neg (by omega), d, a, Nat.mod_eq_of_lt advance,
      Nat.mod_eq_of_lt (show base+dest < 2^64 by omega),
      Nat.mod_eq_of_lt (show base+addend < 2^64 by omega)]
    exact step

-- Any load bias is allowed provided the complete image fits.
-- The loader supplies the initial bytes. This theorem starts at the
-- first LEA and ends just before the next startup block.
theorem result (m : Memory) (base lo hi : Nat) (rows : List (Nat × Nat))
    (valid : table m lo hi (base+first) rows) (count : first + 24 * rows.length = stop)
    (separate : entry + code.length ≤ lo) (ordered : lo ≤ hi) (fits : base + hi ≤ 2^64) :
    run code base rows.length m = some (applyRows base m rows) ∧
    unchanged (applyRows base m rows) m base lo hi := by
  have room : stop < lo := Nat.lt_of_lt_of_le (by decide : stop < entry + code.length) separate
  have before : first < stop := by decide
  rw [run, decoded]
  change loop (base % 2^64) ((base+stop) % 2^64) 24 rows.length ((base+first) % 2^64) m = _ ∧ _
  simp only [
    Nat.mod_eq_of_lt (show base < 2^64 by omega),
    Nat.mod_eq_of_lt (show base+first < 2^64 by omega),
    Nat.mod_eq_of_lt (show base+stop < 2^64 by omega)]
  exact execute m m base (base+first) (base+stop) lo hi rows valid (by omega)
    (by omega) fits (fun _ _ => rfl)

end Relocate
