-- SPDX-License-Identifier: Apache-2.0
import ProcessorCopyLoopMachine
open Isa Isa.Core ProcessorCopyLoopMachine
open ProcessorCopy (bs)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write runM BitVec.add BitVec.sub Op.eval List.range

example : ∀ (base : W) (s : State),
    (pair base s).reg = (
let first := setAll s.reg [(Loc.v 1 0,s.mem.word (s.reg 0+s.reg 3) 32 0),
    (Loc.v 1 1,s.mem.word (s.reg 0+s.reg 3) 32 1),
    (Loc.v 1 2,s.mem.word (s.reg 0+s.reg 3) 32 2),
    (Loc.v 1 3,s.mem.word (s.reg 0+s.reg 3) 32 3),
    (Loc.v 1 4,0),
    (Loc.v 1 5,0),
    (Loc.v 1 6,0),
    (Loc.v 1 7,0)]
  let second := setAll first [(Loc.v 0 0,s.mem.word (s.reg 0+s.reg 3+32) 32 0),
    (Loc.v 0 1,s.mem.word (s.reg 0+s.reg 3+32) 32 1),
    (Loc.v 0 2,s.mem.word (s.reg 0+s.reg 3+32) 32 2),
    (Loc.v 0 3,s.mem.word (s.reg 0+s.reg 3+32) 32 3),
    (Loc.v 0 4,0),
    (Loc.v 0 5,0),
    (Loc.v 0 6,0),
    (Loc.v 0 7,0)]
  let x := s.reg 0+64
  setAll second [(0,x),(16,Op.eval (.borrow 64) x (s.reg 2) 0),
    (19,Op.eval (.ovfSub 64) x (s.reg 2) 0),(17,W.ofBool (x-s.reg 2=0)),(18,W.ext (x-s.reg 2) 63 1)]) :=
  @pair_registers
