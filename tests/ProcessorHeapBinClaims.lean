-- SPDX-License-Identifier: Apache-2.0
import ProcessorHeap
open Isa Isa.Core ProcessorHeap
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
attribute [local irreducible] Mem.word Mem.write runM BitVec.add BitVec.sub BitVec.mul BitVec.ushiftRight

example : ∀ (s : State) (_positive : 0 < (s.reg 6).toNat) (_small : (s.reg 6).toNat ≤ 1024),
    ((s.reg 6+15) >>> 4).toNat = ((s.reg 6).toNat+15)/16 ∧
    1 ≤ ((s.reg 6+15) >>> 4).toNat ∧ ((s.reg 6+15) >>> 4).toNat ≤ 64 :=
  @ProcessorHeap.bin_spec
