-- SPDX-License-Identifier: Apache-2.0
import CycleDispatch

namespace OutputMemory
open Invocation (Memory)
open Output (Buffer Event contents image)

-- Replay the event sequence on a single byte image. In particular,
-- descriptor writes are visible to all subsequent byte and word loads.
def applyEvent (grown m : Memory) : Event → Memory
  | .call .. => grown
  | .word addr x => ⟨Relocate.writeWords m.raw addr [x]⟩
  | .byte addr x => ⟨fun i => if i = addr then BitVec.ofNat 8 x else m.raw i⟩

def intact (before after : Memory) (base addr : Nat) :=
  ∀ i, i < base+88 ∨ base+112 ≤ i → i ≠ addr → after.raw i = before.raw i

def installed (m : Memory) (base ptr cap lim : Nat) (xs : List Nat) :=
  m.word (base+88) = ptr ∧ m.word (base+96) = cap ∧ m.word (base+80) = lim ∧
  contents m.byte ptr xs

def moved (m : Memory) (base ptr cap : Nat) : Memory :=
  ⟨Relocate.writeWords m.raw (base+88) [ptr,cap]⟩

attribute [local irreducible] Relocate.word

private theorem resize (m : Memory) (base ptr cap lim : Nat) (xs : List Nat)
    (bound : xs.length < cap) (apart : Output.separate base ptr cap)
    (saved : m.word (base+80) = lim) (copy : contents m.byte ptr xs) :
    installed (moved m base ptr cap) base ptr cap lim xs ∧
    ∀ i, i < base+88 ∨ base+104 ≤ i → (moved m base ptr cap).raw i = m.raw i := by
  obtain ⟨nz,room,whereAt⟩ := apart
  obtain ⟨⟨first,second,_⟩,kept⟩ := Relocate.written m.raw (base+88) [ptr,cap] (by simp; omega)
  simp only [List.length_cons,List.length_nil] at kept
  refine ⟨⟨first,?_,?_,?_⟩,fun i hi => kept i (by omega)⟩
  · rw [show base+88+8 = base+96 by omega] at second
    exact second
  · exact (Relocate.wordBefore (bound:=base+88) (m:=(moved m base ptr cap).raw) (original:=m.raw)
      (fun i hi => kept i (Or.inl hi)) (base+80) (by omega)).trans saved
  · intro i hi
    have same := kept (ptr+i) (by omega)
    change (some ((moved m base ptr cap).raw (ptr+i))).map BitVec.toNat = _
    rw [show (moved m base ptr cap).raw (ptr+i) = m.raw (ptr+i) from same]
    exact copy i hi

def append (m : Memory) (base ptr n x : Nat) :=
  applyEvent m (applyEvent m m (.byte (ptr+n) x)) (.word (base+104) (n+1))

private theorem pushed (m : Memory) (base ptr cap lim x : Nat) (xs : List Nat)
    (bound : xs.length < cap) (apart : Output.separate base ptr cap)
    (byte : x < 256) (data : installed m base ptr cap lim xs) :
    image (Request.heap (append m base ptr xs.length x)) base ⟨ptr,cap,lim,xs ++ [x]⟩ ∧
    intact m (append m base ptr xs.length x) base (ptr+xs.length) := by
  obtain ⟨nz,room,whereAt⟩ := apart
  obtain ⟨dest,capacity,limit,old⟩ := data
  let n := applyEvent m m (.byte (ptr+xs.length) x)
  obtain ⟨⟨count,_⟩,kept⟩ := Relocate.written n.raw (base+104) [xs.length+1] (by simp; omega)
  simp only [List.length_cons,List.length_nil] at kept
  let after := append m base ptr xs.length x
  have outside : ∀ i, i < base+104 ∨ base+112 ≤ i → after.raw i = n.raw i :=
    fun i hi => kept i (by omega)
  have different : ∀ i, i ≠ ptr+xs.length → n.raw i = m.raw i :=
    fun i hi => if_neg hi
  have same : ∀ p, base ≤ p → p+8 ≤ base+104 → after.word p = m.word p := by
    intro p lo hi
    exact Relocate.wordAt (m:=after.raw) (original:=m.raw) p p (fun i h =>
      (outside (p+i) (by omega)).trans (different (p+i) (by omega)))
  refine ⟨⟨?_,?_,?_,?_,?_⟩,fun i hi diff => (outside i (by omega)).trans (different i diff)⟩
  · exact congrArg some ((same (base+88) (by omega) (by omega)).trans dest)
  · change some (after.word (base+104)) = some (xs ++ [x]).length
    rw [List.length_append,List.length_singleton]
    exact congrArg some count
  · exact congrArg some ((same (base+80) (by omega) (by omega)).trans limit)
  · exact congrArg some ((same (base+96) (by omega) (by omega)).trans capacity)
  · intro i hi
    have hit := Output.appended _ _ _ _ old byte i hi
    simp only [List.length_append,List.length_singleton] at hi
    change (some (after.raw (ptr+i))).map BitVec.toNat = _
    rw [outside _ (by omega)]
    by_cases atEnd : ptr+i = ptr+xs.length
    · simp [n,applyEvent,atEnd] at hit ⊢
      exact hit
    · rw [different _ atEnd]
      simp only [if_neg atEnd] at hit
      exact hit

-- If reallocating, compare with the allocator's return image.
-- Otherwise preservation is relative to the original input heap.
def start (m grown : Memory) (b : Buffer) := if b.size = b.cap then grown else m

theorem effect (m grown : Memory) (base fresh rsp x : Nat) (b : Buffer)
    (before : image (Request.heap m) base b) (layout : Output.valid base fresh b)
    (byte : x < 256) (room : b.size < b.limit)
    (copied : b.size = b.cap → grown.word (base+80) = b.limit ∧ contents grown.byte fresh b.bytes) :
    let after := (Output.effects base fresh rsp x b).foldl (applyEvent grown) m
    image (Request.heap after) base ⟨b.dest fresh,b.room,b.limit,b.bytes ++ [x]⟩ ∧
    intact (start m grown b) after base (b.dest fresh+b.size) := by
  obtain ⟨apart,size,_⟩ := Output.within base fresh b layout room
  by_cases full : b.size = b.cap
  · obtain ⟨limit,old⟩ := copied full
    simp only [Buffer.dest,Buffer.room,if_pos full] at apart size
    obtain ⟨header,same⟩ := resize grown base fresh b.nextCap b.limit b.bytes size apart limit old
    obtain ⟨ok,safe⟩ := pushed _ _ _ _ _ x _ size apart byte header
    simp only [Output.effects,Buffer.dest,Buffer.room,start,if_pos full,List.cons_append,
      List.nil_append,List.foldl_cons,List.foldl_nil]
    refine ⟨ok,fun i hi diff => (safe i hi diff).trans (same i (by omega))⟩
  · obtain ⟨ptr,_,limit,cap,bytes⟩ := before
    simp only [Buffer.dest,Buffer.room,if_neg full] at apart size
    simp only [Output.effects,Buffer.dest,Buffer.room,start,if_neg full,List.nil_append,
      List.foldl_cons,List.foldl_nil]
    exact pushed m base b.ptr b.cap b.limit x b.bytes size apart byte
      ⟨Option.some.inj ptr,Option.some.inj cap,Option.some.inj limit,bytes⟩

end OutputMemory
