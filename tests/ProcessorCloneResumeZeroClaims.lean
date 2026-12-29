-- SPDX-License-Identifier: Apache-2.0
import ProcessorCloneResume
open Isa Isa.Core
open ProcessorCopy (bs)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write runM BitVec.add BitVec.sub Op.eval
example : ∀ (base : W) (s : State) (u : Nat → Loc → W),
    let q := s.mem.word (s.reg 4+128) 8 0
    let n := s.mem.word (s.reg 4+48) 8 0-s.reg 5
    let expected : State :=
      {s with reg := setAll s.reg [(0,0),(1,0),(16,0),(19,0),(17,1),(18,0)],rip := base+300}
    ∀ (_image : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)
    (_pc : s.rip = base+83) (_accepted : n = q) (_zero : q = 0),
    ∃ es, runM X86.fetch Observer.standard 7 u s = some (expected,es) ∧
      ∀ e ∈ es, (e.isStore = false ∧
        (e.size = 0 ∨ e.size = 8 ∧ e.addr ∈ [s.reg 4+48,s.reg 4+128,s.reg 4+32])) ∧
        (e.rip-base).toNat < 518 :=
  @ProcessorCloneResume.zero
