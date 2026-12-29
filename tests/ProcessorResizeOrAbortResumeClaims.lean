-- SPDX-License-Identifier: Apache-2.0
import ProcessorResizeOrAbortAllocate
open Isa Isa.Core ProcessorResizeOrAbort
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write runM BitVec.add BitVec.sub BitVec.mul BitVec.ushiftRight

example : ∀ (base : W) (s : State) (u : Nat → Loc → W),
    let out : State :=
      {reg := setAll s.reg [(0,s.reg 2),(4,s.reg 4+16),
        (16,Op.eval (.carry 64) (s.reg 4) 8 0),(19,Op.eval (.ovfAdd 64) (s.reg 4) 8 0),
        (17,W.ofBool (s.reg 4+8=0)),(18,W.ext (s.reg 4+8) 63 1)]
       mem := s.mem
       rip := s.mem.word (s.reg 4+8) 8 0}
    ∀ (_loaded : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)
    (_pc : s.rip = base+18) (_success : s.reg 0 = 0),
    ∃ n es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      ∀ e ∈ es, ((e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧ e.isStore = false ∧ e.addr = s.reg 4+8)) ∧
        (e.rip-base).toNat < 39 :=
  @resumes
