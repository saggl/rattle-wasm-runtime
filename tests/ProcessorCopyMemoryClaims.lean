-- SPDX-License-Identifier: Apache-2.0
import ProcessorCopy
open Isa Isa.Core ProcessorCopy
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write runM BitVec.add BitVec.sub Op.eval

example : ∀ (s : State) (_lo : 8 ≤ (s.reg 0).toNat) (_hi : (s.reg 0).toNat ≤ 16) (a : W),
    ((s.mem.write (s.reg 1) 8 [s.mem.word (s.reg 3) 8 0]).write (s.reg 0+(-8)+s.reg 1) 8
      [s.mem.word (s.reg 0+(-8)+s.reg 3) 8 0]) a =
    if (a-s.reg 1).toNat < (s.reg 0).toNat then s.mem (s.reg 3+(a-s.reg 1)) else s.mem a :=
  @ProcessorCopy.memory_spec
