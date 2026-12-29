-- SPDX-License-Identifier: Apache-2.0
import ProcessorSlots
open Isa Isa.Core ProcessorSlots

example : ∀ (s : State),
    (if (s.reg 6).toNat < 4 then (4 : W) else s.reg 6).toNat = max 4 (s.reg 6).toNat ∧
      (s.reg 6).toNat ≤ (if (s.reg 6).toNat < 4 then (4 : W) else s.reg 6).toNat ∧
      4 ≤ (if (s.reg 6).toNat < 4 then (4 : W) else s.reg 6).toNat :=
  @ProcessorSlots.wanted_size
