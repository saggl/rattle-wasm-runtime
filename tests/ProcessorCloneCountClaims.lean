-- SPDX-License-Identifier: Apache-2.0
import ProcessorCloneWithin
open Isa Isa.Core
example : ∀ (s : State) (_fits : (s.reg 2).toNat < 2^61),
    (s.reg 2 <<< (3 : Nat)).toNat = (s.reg 2).toNat*8 :=
  @ProcessorCloneWithin.byte_count_bounded
