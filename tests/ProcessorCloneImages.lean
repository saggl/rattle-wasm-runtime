-- SPDX-License-Identifier: Apache-2.0
import ProcessorCloneEnter
import ProcessorSlotsAllocate
open Isa Isa.Core
namespace ProcessorCloneImages
set_option maxRecDepth 8192
abbrev entered := ProcessorCloneEnter.output
open ProcessorSlotsAllocate (wrapperBase heapBase)
attribute [local irreducible] Mem.word Mem.write

def frameStores (s : State) : List W :=
  ProcessorCloneEnter.addresses s ++ [s.reg 4-176,s.reg 4-168,s.reg 4-184,s.reg 4-208,s.reg 4-224]

def wrapper (base : W) (s : State) := ProcessorSlots.growthOutput (base+992) (entered base s)
def inner (base : W) (s : State) := ProcessorResizeOrAbort.entryOutput (wrapperBase (base+992)) (wrapper base s)

theorem wrapper_byte (base : W) (s : State) (a : W)
    (separate : ∀ p ∈ frameStores s, 8 ≤ (a-p).toNat) : (wrapper base s).mem a = s.mem a := by
  apply Eq.trans (ProcessorSlots.growth_byte (base+992) (entered base s) a ?_)
  · apply ProcessorCloneEnter.original_byte
    intro p hp
    exact separate p (List.mem_append_left _ hp)
  · intro p hp
    have sp : (entered base s).reg 4 = s.reg 4-160 := rfl
    rw [sp] at hp
    rw [show s.reg 4-160-16 = s.reg 4-176 by bv_omega,
      show s.reg 4-160-8 = s.reg 4-168 by bv_omega,
      show s.reg 4-160-24 = s.reg 4-184 by bv_omega,
      show s.reg 4-160-48 = s.reg 4-208 by bv_omega] at hp
    apply separate p
    apply List.mem_append_right
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with h | h | h | h <;> simp [h]

theorem inner_byte (base : W) (s : State) (a : W)
    (separate : ∀ p ∈ frameStores s, 8 ≤ (a-p).toNat) : (inner base s).mem a = s.mem a := by
  unfold inner
  rw [ProcessorResizeOrAbort.entry_memory]
  have sp : (wrapper base s).reg 4-16 = s.reg 4-224 := by
    change s.reg 4-160-48-16 = s.reg 4-224
    bv_omega
  rw [sp,Mem.write,ite_eq_right (Nat.not_lt.mpr (separate (s.reg 4-224) (by simp [frameStores])))]
  exact wrapper_byte base s a separate

theorem wrapper_image (base : W) (s : State) (I : Image) (origin : W) (loaded : I.In origin s.mem)
    (separate : ∀ p ∈ frameStores s, ∀ i < I.bytes.length, 8 ≤ (origin+BitVec.ofNat 64 i-p).toNat) :
    I.In origin (wrapper base s).mem := by
  intro i v hv
  exact (wrapper_byte base s _ (fun p hp => separate p hp i (List.getElem?_eq_some_iff.mp hv).1)).trans (loaded i v hv)

theorem inner_image (base : W) (s : State) (I : Image) (origin : W) (loaded : I.In origin s.mem)
    (separate : ∀ p ∈ frameStores s, ∀ i < I.bytes.length, 8 ≤ (origin+BitVec.ofNat 64 i-p).toNat) :
    I.In origin (inner base s).mem := by
  intro i v hv
  exact (inner_byte base s _ (fun p hp => separate p hp i (List.getElem?_eq_some_iff.mp hv).1)).trans (loaded i v hv)


-- Derive the three allocator code-image premises from the original memory.
theorem allocation_images (base : W) (s : State)
    (wrapperLoaded : (ProcessorRun.image ProcessorResizeOrAbort.bs).In (wrapperBase (base+992)) s.mem)
    (resizeLoaded : ProcessorResizeEnter.img.In (wrapperBase (base+992)+48) s.mem)
    (heapLoaded : (ProcessorRun.image ProcessorHeap.bs).In (heapBase (base+992)) s.mem)
    (separate : ∀ p ∈ frameStores s,
      (∀ i < 39, 8 ≤ (wrapperBase (base+992)+BitVec.ofNat 64 i-p).toNat) ∧
      (∀ i < 172, 8 ≤ (wrapperBase (base+992)+48+BitVec.ofNat 64 i-p).toNat) ∧
      (∀ i < 392, 8 ≤ (heapBase (base+992)+BitVec.ofNat 64 i-p).toNat)) :
    (ProcessorRun.image ProcessorResizeOrAbort.bs).In (wrapperBase (base+992)) (wrapper base s).mem ∧
    ProcessorResizeEnter.img.In (wrapperBase (base+992)+48) (inner base s).mem ∧
    (ProcessorRun.image ProcessorHeap.bs).In (heapBase (base+992)) (inner base s).mem := by
  exact ⟨wrapper_image base s _ _ wrapperLoaded (fun p hp => (separate p hp).1),
    inner_image base s _ _ resizeLoaded (fun p hp => (separate p hp).2.1),
    inner_image base s _ _ heapLoaded (fun p hp => (separate p hp).2.2)⟩

#print axioms allocation_images

#print axioms wrapper_image
#print axioms inner_image
end ProcessorCloneImages
