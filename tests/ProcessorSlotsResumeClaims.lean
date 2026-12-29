-- SPDX-License-Identifier: Apache-2.0
-- The allocator's return state is arbitrary; no callee contract is assumed.
import ProcessorSlots
open Isa Isa.Core ProcessorSlots
attribute [local irreducible] Mem.word Mem.write BitVec.add BitVec.sub

example : ∀ (base : W) (s : State) (u : Nat → Loc → W)
    (_loaded : (ProcessorRun.image bs).In base s.mem) (_pc : s.rip = base+126)
    (_stack :
      (∀ j < 8, 8 ≤ (s.reg 4+16+BitVec.ofNat 64 j-descriptor s).toNat) ∧
      (∀ a ∈ [descriptor s,descriptor s+8], ∀ j < 8,
        8 ≤ (s.reg 4+24+BitVec.ofNat 64 j-a).toNat) ∧
      (∀ a ∈ [descriptor s,descriptor s+8,descriptor s+16], ∀ j < 8,
        8 ≤ (s.reg 4+40+BitVec.ofNat 64 j-a).toNat))
    (_code : ∀ a ∈ [descriptor s,descriptor s+8,descriptor s+16], ∀ k < 177,
      8 ≤ (base+BitVec.ofNat 64 k-a).toNat),
    let d := s.mem.word (s.reg 4+32) 8 0
    let n := s.mem.word (s.reg 4+24) 8 0
    let cap := s.mem.word (s.reg 4+16) 8 0
    let old := s.mem.word (d+16) 8 0
    let m := (s.mem.write d 8 [s.reg 0]).write (d+8) 8 [cap]
    let out : State := {
      reg := setAll s.reg [(0,cap),(2,d),(4,s.reg 4+48),(6,n),(7,d),
        (16,Op.eval (.carry 64) old n 0),(19,Op.eval (.ovfAdd 64) old n 0),
        (17,W.ofBool (old+n = 0)),(18,W.ext (old+n) 63 1)]
      mem := m.write (d+16) 8 [old+n]
      rip := s.mem.word (s.reg 4+40) 8 0}
    ∃ n es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      ∀ e ∈ es, ((e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧
        e.addr ∈ if e.isStore then [d,d+8,d+16]
          else [s.reg 4+32,s.reg 4+16,s.reg 4+24,d+16,s.reg 4+40])) ∧
        (e.rip-base).toNat ∈ [126,131,136,139,144,148,153,156,19,23] :=
  @ProcessorSlots.resumes
