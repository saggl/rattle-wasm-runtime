-- SPDX-License-Identifier: Apache-2.0
import ProcessorSlots
open Isa Isa.Core ProcessorSlots
attribute [local irreducible] Mem.word Mem.write BitVec.add BitVec.sub
  entryOutput growthOutput growthWanted wanted

attribute [local irreducible] CountSeparate Saved resumeOutput originalCount requested resizedCapacity

example : ∀ (base : W) (s returned : State)
    (_sumFits : (s.mem.word (s.reg 7+16) 8 0).toNat+(s.reg 6).toNat < 2^64)
    (_sep : CountSeparate s) (_saved : Saved base s returned),
    ((originalCount returned).toNat ≤ (resizedCapacity returned).toNat ∧
      (requested returned).toNat ≤ (resizedCapacity returned).toNat-(originalCount returned).toNat) ∧
    ((resumeOutput returned).mem.word (s.reg 7+16) 8 0).toNat =
      (s.mem.word (s.reg 7+16) 8 0).toNat+(s.reg 6).toNat ∧
    (s.mem.word (s.reg 7+16) 8 0).toNat+(s.reg 6).toNat ≤ (resizedCapacity returned).toNat :=
  @ProcessorSlots.returned_growth
