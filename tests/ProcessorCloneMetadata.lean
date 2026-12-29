-- SPDX-License-Identifier: Apache-2.0
import ProcessorCloneImages
open Isa Isa.Core
namespace ProcessorCloneMetadata
open ProcessorCloneImages (entered inner frameStores)
open ProcessorSlotsAllocate (heapBase view)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] Mem.word Mem.write

-- The computed allocator inputs with memory from before any clone-frame stores.
def initial (base : W) (s : State) : State :=
  {view (base+992) (entered base s) with mem := s.mem}

def addresses (base : W) (s : State) : List W :=
  ProcessorHeap.metadataReads (heapBase (base+992)) (initial base s)

def Separate (base : W) (s : State) : Prop :=
  ∀ a ∈ addresses base s, ∀ p ∈ frameStores s, ∀ j < 8,
    8 ≤ (a+BitVec.ofNat 64 j-p).toNat

theorem word_preserved (base : W) (s : State) (a : W)
    (separate : ∀ p ∈ frameStores s, ∀ j < 8, 8 ≤ (a+BitVec.ofNat 64 j-p).toNat) :
    (view (base+992) (entered base s)).mem.word a 8 0 = s.mem.word a 8 0 := by
  change (inner base s).mem.word a 8 0 = s.mem.word a 8 0
  apply Isa.Abi.word_congr
  intro j hj _
  simp only [Nat.mul_zero,Nat.zero_add]
  exact ProcessorCloneImages.inner_byte base s _ (fun p hp => separate p hp j hj)

theorem metadata (base : W) (s : State) (separate : Separate base s) :
    let hb := heapBase (base+992)
    let v := view (base+992) (entered base s)
    let before := initial base s
    ProcessorHeap.localHeap hb v = ProcessorHeap.localHeap hb before ∧
    ProcessorHeap.page hb v = ProcessorHeap.page hb before ∧
    ProcessorHeap.block hb v = ProcessorHeap.block hb before ∧
    ProcessorHeap.nextBlock hb v = ProcessorHeap.nextBlock hb before ∧
    ProcessorHeap.used hb v = ProcessorHeap.used hb before := by
  apply ProcessorHeap.metadata_congr (heapBase (base+992))
    (view (base+992) (entered base s)) (initial base s) rfl rfl
  intro a ha
  exact word_preserved base s a (separate a ha)

#print axioms word_preserved
#print axioms metadata
end ProcessorCloneMetadata
