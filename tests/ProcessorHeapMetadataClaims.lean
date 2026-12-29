-- SPDX-License-Identifier: Apache-2.0
import ProcessorHeap
open Isa Isa.Core ProcessorHeap
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
attribute [local irreducible] Mem.word Mem.write runM BitVec.add BitVec.sub BitVec.mul BitVec.ushiftRight

example : ∀ (base : W) (s : State)
    (_count : (used base s).toNat < 2^64-1),
    (output base s).reg 0 = 0 ∧ (output base s).reg 2 = block base s ∧
    (output base s).mem.word (page base s+16) 8 0 = nextBlock base s ∧
    ((output base s).mem.word (page base s+24) 8 0).toNat = (used base s).toNat+1 :=
  @ProcessorHeap.metadata
