-- SPDX-License-Identifier: Apache-2.0
import ProcessorSlots
open Isa Isa.Core ProcessorSlots
attribute [local irreducible] Mem.word output BitVec.add

example : ∀ (s : State)
    (_room : (s.mem.word (s.reg 7+16) 8 0).toNat ≤ (s.mem.word (s.reg 7+8) 8 0).toNat ∧
      (s.reg 6).toNat ≤ (s.mem.word (s.reg 7+8) 8 0).toNat - (s.mem.word (s.reg 7+16) 8 0).toNat),
    ((output s).mem.word (s.reg 7+16) 8 0).toNat =
      (s.mem.word (s.reg 7+16) 8 0).toNat+(s.reg 6).toNat ∧
      (s.mem.word (s.reg 7+16) 8 0).toNat+(s.reg 6).toNat ≤ (s.mem.word (s.reg 7+8) 8 0).toNat :=
  @ProcessorSlots.growth
