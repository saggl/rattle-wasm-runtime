-- SPDX-License-Identifier: Apache-2.0
import ProcessorSlots
open Isa Isa.Core ProcessorSlots
attribute [local irreducible] Mem.word Mem.write BitVec.add BitVec.sub
  entryOutput growthOutput growthWanted wanted

attribute [local irreducible] CountSeparate

example : ∀ (base : W) (s returned : State)
    (_sep : CountSeparate s) (_saved : returned.reg 4 = (growthOutput base s).reg 4+8 ∧
      ∀ a ∈ [s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4,s.reg 7+16],
        returned.mem.word a 8 0 = (growthOutput base s).mem.word a 8 0),
    returned.mem.word (returned.reg 4+32) 8 0 = s.reg 7 ∧ returned.mem.word (returned.reg 4+24) 8 0 = s.reg 6 ∧
    returned.mem.word (returned.reg 4+16) 8 0 = growthWanted s ∧ returned.mem.word (returned.mem.word (returned.reg 4+32) 8 0+16) 8 0 = s.mem.word (s.reg 7+16) 8 0 ∧
    returned.mem.word (returned.reg 4+40) 8 0 = s.mem.word (s.reg 4) 8 0 :=
  @ProcessorSlots.returned_inputs
