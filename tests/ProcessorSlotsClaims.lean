-- SPDX-License-Identifier: Apache-2.0
-- Exact existing-capacity execution, with every layout and branch premise exposed.
import ProcessorSlots
open Isa Isa.Core ProcessorSlots
attribute [local irreducible] Mem.word Mem.write BitVec.add BitVec.sub

example : ∀ (base : W) (s : State) (u : Nat → Loc → W)
    (_loaded : (ProcessorRun.image bs).In base s.mem) (_pc : s.rip = base)
    (_room : (s.mem.word (s.reg 7+16) 8 0).toNat ≤ (s.mem.word (s.reg 7+8) 8 0).toNat ∧
      (s.reg 6).toNat ≤ (s.mem.word (s.reg 7+8) 8 0).toNat - (s.mem.word (s.reg 7+16) 8 0).toNat)
    (_return : ∀ j < 8, 8 ≤ (s.reg 4+BitVec.ofNat 64 j-(s.reg 7+16)).toNat)
    (_code : ∀ k < 177, 8 ≤ (base+BitVec.ofNat 64 k-(s.reg 7+16)).toNat),
    let old := s.mem.word (s.reg 7+16) 8 0
    let cap := s.mem.word (s.reg 7+8) 8 0
    let out : State := {
      reg := setAll s.reg [(0,cap-old),(1,old),(2,cap),(4,s.reg 4+8),
        (16,Op.eval (.carry 64) old (s.reg 6) 0),
        (19,Op.eval (.ovfAdd 64) old (s.reg 6) 0),
        (17,W.ofBool (old+s.reg 6 = 0)),(18,W.ext (old+s.reg 6) 63 1)]
      mem := s.mem.write (s.reg 7+16) 8 [old+s.reg 6]
      rip := s.mem.word (s.reg 4) 8 0}
    ∃ n es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      ∀ e ∈ es, ((e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧
        if e.isStore then e.addr = s.reg 7+16 else e.addr ∈ [s.reg 7+16,s.reg 7+8,s.reg 4])) ∧
        (e.rip-base).toNat < 24 :=
  @ProcessorSlots.result
