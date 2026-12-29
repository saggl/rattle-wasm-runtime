-- SPDX-License-Identifier: Apache-2.0
import ProcessorCloneImages
open Isa Isa.Core
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] Mem.word Mem.write

example : ∀ (base : W) (s : State) (I : Image) (origin : W),
    (∀ i v, I.bytes[i]? = some v → s.mem (origin+BitVec.ofNat 64 i) = v) →
    (∀ a ∈ [s.reg 4-8,s.reg 4-16,s.reg 4-24,s.reg 4-152,s.reg 4-144,s.reg 4-136,
      s.reg 4-120,s.reg 4-112,s.reg 4-104,s.reg 4-160], ∀ i < I.bytes.length,
      8 ≤ (origin+BitVec.ofNat 64 i-a).toNat) →
    ∀ i v, I.bytes[i]? = some v →
      (ProcessorCloneEnter.output base s).mem (origin+BitVec.ofNat 64 i) = v :=
  @ProcessorCloneEnter.image_preserved

example : ∀ (base : W) (s : State) (a : W),
    (∀ p ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48], 8 ≤ (a-p).toNat) →
    (ProcessorSlots.growthOutput base s).mem a = s.mem a := @ProcessorSlots.growth_byte

example : ∀ (base : W) (s : State),
    let wb := base+992-21808
    let hb := wb+48-3872
    let slot := ProcessorCloneEnter.output base s
    let wrapper := ProcessorSlots.growthOutput (base+992) slot
    let inner := ProcessorResizeOrAbort.entryOutput wb wrapper
    (∀ i v, ProcessorResizeOrAbort.bs[i]? = some v → s.mem (wb+BitVec.ofNat 64 i) = v) →
    (∀ i v, ProcessorResizeEnter.bs[i]? = some v → s.mem (wb+48+BitVec.ofNat 64 i) = v) →
    (∀ i v, ProcessorHeap.bs[i]? = some v → s.mem (hb+BitVec.ofNat 64 i) = v) →
    (∀ p ∈ [s.reg 4-8,s.reg 4-16,s.reg 4-24,s.reg 4-152,s.reg 4-144,s.reg 4-136,
      s.reg 4-120,s.reg 4-112,s.reg 4-104,s.reg 4-160,
      s.reg 4-176,s.reg 4-168,s.reg 4-184,s.reg 4-208,s.reg 4-224],
      (∀ i < 39, 8 ≤ (wb+BitVec.ofNat 64 i-p).toNat) ∧
      (∀ i < 172, 8 ≤ (wb+48+BitVec.ofNat 64 i-p).toNat) ∧
      (∀ i < 392, 8 ≤ (hb+BitVec.ofNat 64 i-p).toNat)) →
    (∀ i v, ProcessorResizeOrAbort.bs[i]? = some v → wrapper.mem (wb+BitVec.ofNat 64 i) = v) ∧
    (∀ i v, ProcessorResizeEnter.bs[i]? = some v → inner.mem (wb+48+BitVec.ofNat 64 i) = v) ∧
    (∀ i v, ProcessorHeap.bs[i]? = some v → inner.mem (hb+BitVec.ofNat 64 i) = v) :=
  @ProcessorCloneImages.allocation_images
