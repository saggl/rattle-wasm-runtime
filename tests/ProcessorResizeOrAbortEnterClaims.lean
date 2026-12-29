-- SPDX-License-Identifier: Apache-2.0
import ProcessorResizeOrAbortAllocate
open Isa Isa.Core ProcessorResizeOrAbort
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write runM BitVec.add BitVec.sub BitVec.mul BitVec.ushiftRight

example : ∀ (base : W) (s : State) (u : Nat → Loc → W),
    let out : State :=
      {reg := setAll s.reg [(4,s.reg 4-16),(16,Op.eval (.borrow 64) (s.reg 4-8) (s.reg 15) 0),
        (19,Op.eval (.ovfSub 64) (s.reg 4-8) (s.reg 15) 0),
        (17,W.ofBool (s.reg 4-8-s.reg 15=0)),(18,W.ext (s.reg 4-8-s.reg 15) 63 1)]
       mem := s.mem.write (s.reg 4-16) 8 [base+18]
       rip := base+48}
    ∀ (_loaded : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)
    (_pc : s.rip = base)
    (_stack : 8 ≤ (s.reg 4).toNat ∧ (s.reg 4).toNat < 2^63 ∧ (s.reg 15).toNat ≤ (s.reg 4).toNat-8)
    (_code : ∀ i < 39, 8 ≤ (base+BitVec.ofNat 64 i-(s.reg 4-16)).toNat),
    ∃ n es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      ∀ e ∈ es, ((e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧ e.isStore = true ∧ e.addr = s.reg 4-16)) ∧
        (e.rip-base).toNat < 39 :=
  @enters
