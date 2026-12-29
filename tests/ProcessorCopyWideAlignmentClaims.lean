-- SPDX-License-Identifier: Apache-2.0
import ProcessorCopyWideMachine
open Isa Isa.Core
open ProcessorCopy (bs)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write runM BitVec.add BitVec.sub Op.eval
attribute [local irreducible] ProcessorCopyLoopMachine.iterate ProcessorCopyLoopMachine.pair

example : ∀ (base : W) (s : State), ProcessorCopyWideMachine.alignment base s =
    let q := W.ext (W.ext (s.reg 1) 0 32 &&& 31) 0 32
    let x := 64-q
    {reg := setAll s.reg [(7,q),(0,x),(16,Op.eval (.borrow 64) 64 q 0),
      (19,Op.eval (.ovfSub 64) 64 q 0),(17,W.ofBool (x=0)),(18,W.ext x 63 1)],
     mem := s.mem,rip := base+408} := @ProcessorCopyWideMachine.alignment_state
