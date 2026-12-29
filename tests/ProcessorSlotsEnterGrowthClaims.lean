-- SPDX-License-Identifier: Apache-2.0
-- Growth setup ends at the allocator entry, after the hardware CALL.
import ProcessorSlots
open Isa Isa.Core ProcessorSlots
attribute [local irreducible] growthWanted Mem.word Mem.write BitVec.add BitVec.sub Op.eval W.ext

example : ∀ (base : W) (s : State) (u : Nat → Loc → W)
    (_loaded : (ProcessorRun.image bs).In base s.mem) (_pc : s.rip = base)
    (_growth : (s.mem.word (s.reg 7+16) 8 0).toNat ≤ (s.mem.word (s.reg 7+8) 8 0).toNat ∧
      (s.mem.word (s.reg 7+8) 8 0).toNat-(s.mem.word (s.reg 7+16) 8 0).toNat < (s.reg 6).toNat ∧
      (s.mem.word (s.reg 7+16) 8 0).toNat+(s.reg 6).toNat < 2^64)
    (_stack : 48 ≤ (s.reg 4).toNat ∧ (s.reg 4).toNat < 2^63 ∧ (s.reg 15).toNat ≤ (s.reg 4).toNat-40)
    (_pointer : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24], ∀ j < 8,
      8 ≤ (s.reg 7+BitVec.ofNat 64 j-a).toNat)
    (_code : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48], ∀ k < 177,
      8 ≤ (base+BitVec.ofNat 64 k-a).toNat),
    let cap : W := growthWanted s
    let m := (s.mem.write (s.reg 4-16) 8 [s.reg 6]).write (s.reg 4-8) 8 [s.reg 7]
    let m := m.write (s.reg 4-24) 8 [cap]
    let out : State := {
      reg := setAll s.reg [(0,4),(1,cap),(2,s.mem.word (s.reg 7+8) 8 0),(4,s.reg 4-48),
        (6,s.mem.word (s.reg 7) 8 0),(7,s.reg 4-40),(8,8),(9,8),
        (16,Op.eval (.borrow 64) (s.reg 4-40) (s.reg 15) 0),
        (19,Op.eval (.ovfSub 64) (s.reg 4-40) (s.reg 15) 0),
        (17,W.ofBool (s.reg 4-40-s.reg 15 = 0)),(18,W.ext (s.reg 4-40-s.reg 15) 63 1)]
      mem := m.write (s.reg 4-48) 8 [base+126]
      rip := base+(-21808)}
    ∃ n es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      ∀ e ∈ es, ((e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧
        e.addr ∈ if e.isStore then [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48]
          else [s.reg 7+16,s.reg 7+8,s.reg 7])) ∧ (e.rip-base).toNat < 126 :=
  @ProcessorSlots.enters_growth
