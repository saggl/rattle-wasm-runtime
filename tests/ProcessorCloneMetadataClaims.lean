-- SPDX-License-Identifier: Apache-2.0
import ProcessorCloneMetadata
open Isa Isa.Core
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] Mem.word Mem.write BitVec.add BitVec.sub BitVec.mul BitVec.ushiftRight
attribute [local irreducible] ProcessorSlotsAllocate.view ProcessorCloneEnter.output

example : ∀ (base : W) (s t : State),
    let tls := t.reg 14+(base+268825280)
    let h := t.mem.word tls 8 0
    let k := (t.reg 6+15) >>> 4
    let bin := k*8+(h+32)
    let page := t.mem.word bin 8 0
    let block := t.mem.word (page+16) 8 0
    let next := t.mem.word block 8 0
    let used := t.mem.word (page+24) 8 0
    s.reg 14 = t.reg 14 → s.reg 6 = t.reg 6 →
    (∀ a ∈ [tls,bin,page+16,block,page+24], s.mem.word a 8 0 = t.mem.word a 8 0) →
    ProcessorHeap.localHeap base s = h ∧
    ProcessorHeap.page base s = page ∧
    ProcessorHeap.block base s = block ∧
    ProcessorHeap.nextBlock base s = next ∧
    ProcessorHeap.used base s = used := @ProcessorHeap.metadata_congr

example : ∀ (base : W) (s : State) (a : W),
    (∀ p ∈ [s.reg 4-8,s.reg 4-16,s.reg 4-24,s.reg 4-152,s.reg 4-144,s.reg 4-136,
      s.reg 4-120,s.reg 4-112,s.reg 4-104,s.reg 4-160,
      s.reg 4-176,s.reg 4-168,s.reg 4-184,s.reg 4-208,s.reg 4-224],
      ∀ j < 8, 8 ≤ (a+BitVec.ofNat 64 j-p).toNat) →
    (ProcessorSlotsAllocate.view (base+992) (ProcessorCloneEnter.output base s)).mem.word a 8 0 =
      s.mem.word a 8 0 := @ProcessorCloneMetadata.word_preserved

example : ∀ (base : W) (s : State), ProcessorCloneMetadata.Separate base s →
    let hb := ProcessorSlotsAllocate.heapBase (base+992)
    let v := ProcessorSlotsAllocate.view (base+992) (ProcessorCloneEnter.output base s)
    let before := ProcessorCloneMetadata.initial base s
    ProcessorHeap.localHeap hb v = ProcessorHeap.localHeap hb before ∧
    ProcessorHeap.page hb v = ProcessorHeap.page hb before ∧
    ProcessorHeap.block hb v = ProcessorHeap.block hb before ∧
    ProcessorHeap.nextBlock hb v = ProcessorHeap.nextBlock hb before ∧
    ProcessorHeap.used hb v = ProcessorHeap.used hb before := @ProcessorCloneMetadata.metadata
