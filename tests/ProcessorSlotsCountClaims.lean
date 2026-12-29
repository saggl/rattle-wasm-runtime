-- SPDX-License-Identifier: Apache-2.0
import ProcessorSlots
open Isa Isa.Core ProcessorSlots
attribute [local irreducible] Mem.word Mem.write BitVec.add BitVec.sub
  entryOutput growthOutput growthWanted wanted

example : ∀ (base : W) (s : State) (_sep : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48], ∀ j < 8,
      8 ≤ (s.reg 7+16+BitVec.ofNat 64 j-a).toNat),
    (growthOutput base s).mem.word (s.reg 7+16) 8 0 = s.mem.word (s.reg 7+16) 8 0 :=
  @ProcessorSlots.growth_count
