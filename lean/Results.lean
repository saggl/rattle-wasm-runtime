-- SPDX-License-Identifier: Apache-2.0
import RequestCode

namespace Results
open Invocation
open Resolution (Triple)
open Command.Result Command.Response

-- Only byte and word vectors are observed by the wrapper. Read their
-- elements directly from the memory returned by this invocation.
def heap (m : Memory) : Wrapper.Heap := fun w p cap n =>
  if n ≤ cap then
    some ⟨List.ofFn (fun i : Fin n => BitVec.ofNat w
      (if w = 8 then (m.raw (p+i.val)).toNat else m.word (p+8*i.val))), by simp⟩
  else none

private theorem readback (m : Memory) (w p cap n : Nat) (xs : List Nat)
    (len : n = xs.length) (bound : n ≤ cap)
    (equal : ∀ i (h : i < xs.length),
      (BitVec.ofNat w (if w = 8 then (m.raw (p+i)).toNat else m.word (p+8*i))).toNat = xs[i]) :
    ∃ ys, heap m w p cap n = some ys ∧ ys.val.map BitVec.toNat = xs := by
  subst n
  unfold heap
  rw [if_pos bound]
  refine ⟨_,rfl,?_⟩
  apply List.ext_getElem
  · rw [List.length_map, List.length_ofFn]
  intro i _ hi
  rw [List.getElem_map, List.getElem_ofFn]
  exact equal i hi

structure Buffer where
  ptr : Nat
  cap : Nat
  len : Nat

def stored (m : Memory) (b : Buffer) (xs : List Nat) :=
  b.len = xs.length ∧ b.len ≤ b.cap ∧ b.ptr + 8*b.cap < 2^64 ∧
  ∀ i (h : i < xs.length), m.word (b.ptr+8*i) = xs[i]

def channel (m : Memory) (ptr : Nat) : Option (Nat × List Nat) → Prop
  | none => m.word (ptr+88) = 0
  | some (_,xs) =>
    let p := m.word (ptr+88)
    let cap := m.word (ptr+96)
    p ≠ 0 ∧ p+cap < 2^64 ∧ xs.length ≤ cap ∧ m.word (ptr+104) = xs.length ∧
    ∀ i (h : i < xs.length), (m.raw (p+i)).toNat = xs[i]

-- The MOVUPS copies place output at +384 and its length at +400.
-- The output pointer is tested even when its byte count is zero.
def finish (m : Memory) (ptr pages steps : Nat) (buf : Buffer) : Wrapper.Regs :=
  let remaining := m.word ((ptr+24) % 2^64)
  let used := pages - (if pages ≤ remaining then pages else remaining)
  let output := m.word ((ptr+88) % 2^64)
  if output = 0 then ⟨0,buf.ptr,buf.cap,buf.len,steps,used,0⟩ else
    ⟨1,output,m.word ((ptr+96) % 2^64),m.word ((ptr+104) % 2^64),steps,used,0⟩

theorem report {I S : Type} (run : Batch.Run I S) (all : List (Batch.Instance I))
    (main : Nat) (failed : Bool) (m : Memory) (ptr pages : Nat) (s : Batch.Store S)
    (budget : Invoke.Fuel) (b : Buffer) (xs : List Nat)
    (room : ptr + 112 < 2^64) (remaining : m.word (ptr+24) = s.pages_left)
    (output : channel m ptr s.output) (values : stored m b xs) :
    Wrapper.reportAt (heap m) (finish m ptr pages budget.2 b)
      (Batch.requests run all main failed s budget pages xs []) := by
  have sub : pages - (if pages ≤ s.pages_left then pages else s.pages_left) =
      pages - s.pages_left := by split <;> omega
  rw [Batch.requests]
  simp only [finish, Nat.mod_eq_of_lt (show ptr+24 < 2^64 by omega),
    Nat.mod_eq_of_lt (show ptr+88 < 2^64 by omega), Nat.mod_eq_of_lt (show ptr+96 < 2^64 by omega),
    Nat.mod_eq_of_lt (show ptr+104 < 2^64 by omega), remaining, sub]
  cases h : s.output with
  | none =>
    rw [h] at output
    change m.word (ptr+88) = 0 at output
    obtain ⟨len,cap,_,data⟩ := values
    rw [if_pos output]
    refine ⟨rfl,rfl,rfl,?_⟩
    refine readback m 64 b.ptr b.cap b.len xs len cap ?_
    intro i hi
    rw [if_neg (by decide : (64 : Nat) ≠ 8),BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (Relocate.wordFits m.raw (b.ptr+8*i))).trans (data i hi)
  | some pair =>
    obtain ⟨_,ys⟩ := pair
    rw [h] at output
    obtain ⟨nz,_,cap,len,data⟩ := output
    rw [if_neg nz]
    refine ⟨rfl,rfl,rfl,?_⟩
    refine readback m 8 (m.word (ptr+88)) (m.word (ptr+96)) (m.word (ptr+104)) ys len (Nat.le_trans (Nat.le_of_eq len) cap) ?_
    intro i hi
    rw [if_pos rfl,BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (m.raw (m.word (ptr+88)+i)).isLt).trans (data i hi)

-- The input slices, store and instance records are independent of
-- the live allocation. A word store can change only its own slot.
def separate (P : Memory → Prop) (m : Memory) (b : Buffer) :=
  ∀ n : Memory, Relocate.unchanged n.raw m.raw b.ptr 0 (8*b.cap) → P n

def valid (P : Memory → Prop) (m : Memory) (b : Buffer) (xs : List Nat) :=
  stored m b xs ∧ separate P m b

def write (m : Memory) (b : Buffer) (x : Nat) : Memory × Buffer :=
  (⟨Relocate.writeWords m.raw ((b.ptr + 8*b.len) % 2^64) [x]⟩,
   {b with len := (b.len+1) % 2^64})

theorem written (P : Memory → Prop) (m : Memory) (b : Buffer) (xs : List Nat) (x : Nat)
    (ok : valid P m b xs) (space : b.len < b.cap) (fits : x < 2^64) :
    valid P (write m b x).1 (write m b x).2 (xs ++ [x]) := by
  obtain ⟨⟨len,_,room,items⟩,sep⟩ := ok
  have pos := Nat.mod_eq_of_lt (show b.ptr+8*b.len < 2^64 by omega)
  have size := Nat.mod_eq_of_lt (show b.len+1 < 2^64 by omega)
  have changed := Relocate.written m.raw (b.ptr+8*b.len) [x] (by simp [fits])
  obtain ⟨⟨updated,_⟩,kept⟩ := changed
  simp only [List.length_cons,List.length_nil] at kept
  simp only [write,pos,size]
  refine ⟨⟨by simp [len],space,room,?_⟩,?_⟩
  · intro i hi
    by_cases inside : i < xs.length
    · rw [List.getElem_append_left inside]
      exact (Relocate.wordBefore (fun j hj => kept j (Or.inl hj)) (b.ptr+8*i)
        (by omega)).trans (items i inside)
    · simp only [List.length_append,List.length_cons,List.length_nil] at hi
      have last : i = xs.length := by omega
      subst i
      rw [List.getElem_append_right (Nat.le_refl _)]
      simpa only [len, Nat.sub_self, List.getElem_cons_zero] using updated
  · intro n next
    apply sep
    intro i outside
    exact (next i outside).trans (kept i (by omega))

-- The allocator may move the buffer. Its contract covers the
-- previous contents and the disjoint regions, before the word write.
abbrev Resize := Memory → Int → Wrapper.Registers → Nat × Memory

def allocate (resize : Resize) (slot : Nat) (m : Memory) (b : Buffer) (cap : Nat) :=
  resize m RequestCode.resizeOffset (slot,b.ptr,b.len,cap,8,8)

def growth (resize : Resize) (slot : Nat) (P : Memory → Prop) (m : Memory) (b : Buffer)
    (xs : List Nat) :=
  b.len = b.cap →
    let cap := max 4 (2*b.len)
    let (ptr,next) := allocate resize slot m b cap
    valid P next ⟨ptr,cap,b.len⟩ xs

def append (resize : Resize) (slot : Nat) (m : Memory) (b : Buffer) (x : Nat) :=
  if b.len = b.cap then
    let twice := (b.len * 2) % 2^64
    let cap := if twice ≥ 4 then twice else 4
    let (ptr,next) := allocate resize slot m b cap
    write next ⟨ptr,cap,b.len⟩ x
  else write m b x

theorem appended (resize : Resize) (slot : Nat) (P : Memory → Prop) (m : Memory)
    (b : Buffer) (xs : List Nat) (x : Nat)
    (ok : valid P m b xs) (canGrow : growth resize slot P m b xs) (fits : x < 2^64) :
    let out := append resize slot m b x
    valid P out.1 out.2 (xs ++ [x]) := by
  have count := ok.1.2.1
  have room := ok.1.2.2.1
  simp only [append]
  by_cases full : b.len = b.cap
  · rw [if_pos full]
    have cap : (if (b.len*2)%2^64 ≥ 4 then (b.len*2)%2^64 else 4) = max 4 (2*b.len) := by
      rw [Nat.mod_eq_of_lt (by omega)]
      split <;> omega
    rw [cap]
    exact written _ _ _ _ _ (canGrow full) (by simp; omega) fits
  · rw [if_neg full]
    exact written _ _ _ _ _ ok (by omega) fits

end Results
