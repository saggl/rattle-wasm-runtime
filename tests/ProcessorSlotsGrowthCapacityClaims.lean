-- SPDX-License-Identifier: Apache-2.0
import ProcessorSlots
open Isa Isa.Core ProcessorSlots
attribute [local irreducible] growthWanted Mem.word

example : ∀ (s : State)
    (_room : (s.mem.word (s.reg 7+16) 8 0).toNat+(s.reg 6).toNat < 2^64),
    (growthWanted s).toNat = max 4
      (max ((s.mem.word (s.reg 7+16) 8 0).toNat+(s.reg 6).toNat)
        (min (2^64-1) (2*(s.mem.word (s.reg 7+8) 8 0).toNat))) :=
  @ProcessorSlots.growth_wanted_size
