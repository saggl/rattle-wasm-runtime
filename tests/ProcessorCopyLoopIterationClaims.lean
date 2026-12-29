-- SPDX-License-Identifier: Apache-2.0
import ProcessorCopyLoopMachine
open Isa Isa.Core ProcessorCopyLoopMachine
open ProcessorCopy (bs)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write runM BitVec.add BitVec.sub Op.eval List.range
attribute [local irreducible] iterate pair

example : ∀ (base : W) (s : State), iterate base 0 s = s := @iterate_zero
example : ∀ (base : W) (s : State) (n : Nat),
    iterate base (n+1) s = iterate base n (pair base s) := @iterate_succ
example : ∀ (base : W) (s : State), (pair base s).rip =
    if (s.reg 0+64).toNat < (s.reg 2).toNat then base+408 else base+439 := @pair_next
example : ∀ (base : W) (s : State), (pair base s).mem =
    (s.mem.write (s.reg 0+s.reg 1) 32
      [s.mem.word (s.reg 0+s.reg 3) 32 0,s.mem.word (s.reg 0+s.reg 3) 32 1,
       s.mem.word (s.reg 0+s.reg 3) 32 2,s.mem.word (s.reg 0+s.reg 3) 32 3]).write (s.reg 0+s.reg 1+32) 32
      [s.mem.word (s.reg 0+s.reg 3+32) 32 0,s.mem.word (s.reg 0+s.reg 3+32) 32 1,
       s.mem.word (s.reg 0+s.reg 3+32) 32 2,s.mem.word (s.reg 0+s.reg 3+32) 32 3] := @pair_memory
