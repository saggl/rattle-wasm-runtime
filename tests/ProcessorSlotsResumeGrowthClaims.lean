-- SPDX-License-Identifier: Apache-2.0
import ProcessorSlots
open Isa Isa.Core ProcessorSlots
attribute [local irreducible] Mem.word resumeOutput BitVec.add

example : ∀ (s : State)
    (_room : (s.mem.word (descriptor s+16) 8 0).toNat ≤ (s.mem.word (s.reg 4+16) 8 0).toNat ∧
      (s.mem.word (s.reg 4+24) 8 0).toNat ≤
        (s.mem.word (s.reg 4+16) 8 0).toNat-(s.mem.word (descriptor s+16) 8 0).toNat),
    ((resumeOutput s).mem.word (descriptor s+16) 8 0).toNat =
      (s.mem.word (descriptor s+16) 8 0).toNat+(s.mem.word (s.reg 4+24) 8 0).toNat ∧
      (s.mem.word (descriptor s+16) 8 0).toNat+(s.mem.word (s.reg 4+24) 8 0).toNat ≤
        (s.mem.word (s.reg 4+16) 8 0).toNat :=
  @ProcessorSlots.resumed_growth
