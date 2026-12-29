-- SPDX-License-Identifier: Apache-2.0
import ProcessorCopyWideMachine
open Isa Isa.Core
open ProcessorCopy (bs)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write runM BitVec.add BitVec.sub Op.eval
attribute [local irreducible] ProcessorCopyLoopMachine.iterate ProcessorCopyLoopMachine.pair

example : ∀ (base : W) (s : State),
    ((ProcessorCopyWideMachine.setup base s).reg 0).toNat = 64-(s.reg 1).toNat%32 :=
  @ProcessorCopyWideMachine.setup_index

example : ∀ (s : State),
    let off := 64-(s.reg 1).toNat%32
    let n := ((s.reg 0).toNat-1-off)/64
    ∀ (_large : 128 < (s.reg 0).toNat),
    0 < n ∧ off+64*n < (s.reg 0).toNat ∧
    off+64*(n-1) < (s.reg 0).toNat-64 ∧ (s.reg 0).toNat-64 ≤ off+64*n :=
  @ProcessorCopyWideMachine.count_bounds
