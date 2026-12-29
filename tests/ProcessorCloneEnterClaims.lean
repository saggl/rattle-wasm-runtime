-- SPDX-License-Identifier: Apache-2.0
import ProcessorCloneEnter
open Isa Isa.Core
open ProcessorCopy (bs)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write runM BitVec.add BitVec.sub Op.eval

example : ∀ (base : W) (s : State) (u : Nat → Loc → W),
    let pointer := s.mem.word (s.reg 7+0) 8 0
    let capacity := s.mem.word (s.reg 7+8) 8 0
    let count := s.mem.word (s.reg 7+16) 8 0
    let m0 := ((s.mem.write (s.reg 4-8) 8 [s.reg 3]).write (s.reg 4-16) 8 [s.reg 5]).write (s.reg 4-24) 8 [s.reg 2]
    let m1 := (m0.write (s.reg 4-152) 8 [pointer]).write (s.reg 4-144) 8 [capacity]
    let m2 := (m1.write (s.reg 4-136) 8 [count]).write (s.reg 4-120) 8 [pointer]
    let m3 := (m2.write (s.reg 4-112) 8 [capacity]).write (s.reg 4-104) 8 [count]
    let expected : State :=
      {reg := setAll s.reg [(0,capacity),(3,s.reg 6),(4,s.reg 4-160),(5,count),
        (6,s.reg 2),(7,s.reg 4-120),(8,pointer),
        (16,Op.eval (.borrow 64) (s.reg 4-152) (s.reg 15) 0),
        (19,Op.eval (.ovfSub 64) (s.reg 4-152) (s.reg 15) 0),
        (17,W.ofBool (s.reg 4-152-s.reg 15=0)),(18,W.ext (s.reg 4-152-s.reg 15) 63 1)]
       mem := m3.write (s.reg 4-160) 8 [base+83]
       rip := base+992}
    let stores := [s.reg 4-8,s.reg 4-16,s.reg 4-24,s.reg 4-152,s.reg 4-144,s.reg 4-136,
      s.reg 4-120,s.reg 4-112,s.reg 4-104,s.reg 4-160]
    let footprint : Event → Prop := fun e => (e.size = 0 ∧ e.isStore = false) ∨
      (e.size = 8 ∧ e.addr ∈ if e.isStore then stores else [s.reg 7,s.reg 7+8,s.reg 7+16])
    ∀ (_image : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)
    (_pc : s.rip = base)
    (_room : 160 ≤ (s.reg 4).toNat ∧ (s.reg 4).toNat < 2^63 ∧ (s.reg 15).toNat ≤ (s.reg 4).toNat-152)
    (_descriptor : ∀ a ∈ [s.reg 4-8,s.reg 4-16,s.reg 4-24], ∀ off ∈ [0,8,16], ∀ j < 8,
      8 ≤ (s.reg 7+BitVec.ofNat 64 off+BitVec.ofNat 64 j-a).toNat)
    (_code : ∀ a ∈ stores, ∀ i < 518, 8 ≤ (base+BitVec.ofNat 64 i-a).toNat),
    ∃ n es, runM X86.fetch Observer.standard n u s = some (expected,es) ∧
      ∀ e ∈ es, footprint e ∧ (e.rip-base).toNat < 518 :=
  @ProcessorCloneEnter.enters
