-- SPDX-License-Identifier: Apache-2.0
import ProcessorSlots
open Isa Isa.Core ProcessorSlots
attribute [local irreducible] Mem.word Mem.write BitVec.add BitVec.sub
  entryOutput growthOutput growthWanted wanted

example : ∀ (base : W) (s : State),
    let small := entryOutput base s
    small.mem.word (small.reg 4) 8 0 = base+126 ∧
    small.mem.word (small.reg 4+24) 8 0 = wanted s ∧
    small.mem.word (small.reg 4+32) 8 0 = s.reg 6 ∧
    small.mem.word (small.reg 4+40) 8 0 = s.reg 7 ∧
    small.mem.word (small.reg 4+48) 8 0 = s.mem.word (s.reg 4) 8 0 :=
  @ProcessorSlots.entry_stack

example : ∀ (base : W) (s : State),
    let grown := growthOutput base s
    grown.mem.word (grown.reg 4) 8 0 = base+126 ∧
    grown.mem.word (grown.reg 4+24) 8 0 = growthWanted s ∧
    grown.mem.word (grown.reg 4+32) 8 0 = s.reg 6 ∧
    grown.mem.word (grown.reg 4+40) 8 0 = s.reg 7 ∧
    grown.mem.word (grown.reg 4+48) 8 0 = s.mem.word (s.reg 4) 8 0 :=
  @ProcessorSlots.growth_stack
