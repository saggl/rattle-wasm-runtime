-- SPDX-License-Identifier: Apache-2.0
import ProcessorSlotsAllocate
open Isa Isa.Core
attribute [local irreducible] Mem.word Mem.write

example : ∀ (base : W) (s : State),
    let m := (((ProcessorSlotsAllocate.memory base s).write (s.reg 7) 8 [ProcessorSlotsAllocate.block base s]).write
      (s.reg 7+8) 8 [ProcessorSlots.growthWanted s]).write (s.reg 7+16) 8 [s.reg 6]
    m.word (s.reg 7) 8 0 = ProcessorSlotsAllocate.block base s ∧
    m.word (s.reg 7+8) 8 0 = ProcessorSlots.growthWanted s ∧
    m.word (s.reg 7+16) 8 0 = s.reg 6 := @ProcessorSlotsAllocate.final_words
