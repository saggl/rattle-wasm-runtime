-- SPDX-License-Identifier: Apache-2.0
import ProcessorCopyLoop
open Isa Isa.Core ProcessorCopyLoopMachine
open ProcessorCopy (bs)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write runM BitVec.add BitVec.sub Op.eval List.range

example : ∀ (base : W) (s : State) (n : Nat)
    (_small : 64*n < 2^64)
    (_apart : ∀ j < 64*n, 64*n ≤ (s.reg 0+s.reg 3+BitVec.ofNat 64 j-(s.reg 0+s.reg 1)).toNat) (a : W),
    (iterate base n s).mem a = if (a-(s.reg 0+s.reg 1)).toNat < 64*n then
      s.mem (s.reg 0+s.reg 3+(a-(s.reg 0+s.reg 1))) else s.mem a :=
  @ProcessorCopyLoop.iterate_memory
