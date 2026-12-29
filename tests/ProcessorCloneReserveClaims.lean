-- SPDX-License-Identifier: Apache-2.0
import ProcessorCloneReserve
open Isa Isa.Core
open ProcessorCopy (bs)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write runM BitVec.add BitVec.sub Op.eval

example : ∀ (base : W) (s : State) (u : Nat → Loc → W),
    let capacity := s.mem.word (s.reg 7+8) 8 0
    let count := s.mem.word (s.reg 7+16) 8 0
    let stores := [s.reg 4-8,s.reg 4-16,s.reg 4-24,s.reg 4-152,s.reg 4-144,s.reg 4-136,
      s.reg 4-120,s.reg 4-112,s.reg 4-104,s.reg 4-160]
    let entered := ProcessorCloneEnter.output base s
    let expected : State :=
      {reg := setAll entered.reg [(0,capacity-count),(1,count),(2,capacity),(4,s.reg 4-152),
        (16,Op.eval (.carry 64) count (s.reg 2) 0),(19,Op.eval (.ovfAdd 64) count (s.reg 2) 0),
        (17,W.ofBool (count+s.reg 2=0)),(18,W.ext (count+s.reg 2) 63 1)]
       mem := (ProcessorCloneEnter.memory base s).write (s.reg 4-104) 8 [count+s.reg 2]
       rip := base+83}
    ∀ (_image : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)
    (_pc : s.rip = base)
    (_stack : 160 ≤ (s.reg 4).toNat ∧ (s.reg 4).toNat < 2^63 ∧ (s.reg 15).toNat ≤ (s.reg 4).toNat-152)
    (_descriptor : ∀ a ∈ [s.reg 4-8,s.reg 4-16,s.reg 4-24], ∀ off ∈ [0,8,16], ∀ j < 8,
      8 ≤ (s.reg 7+BitVec.ofNat 64 off+BitVec.ofNat 64 j-a).toNat)
    (_code : ∀ a ∈ stores, ∀ i < 518, 8 ≤ (base+BitVec.ofNat 64 i-a).toNat)
    (_slots : ∀ i v, ProcessorSlots.bs[i]? = some v → s.mem (base+992+BitVec.ofNat 64 i) = v)
    (_slotsCode : ∀ a ∈ stores, ∀ i < 177, 8 ≤ (base+992+BitVec.ofNat 64 i-a).toNat)
    (_room : count.toNat ≤ capacity.toNat ∧ (s.reg 2).toNat ≤ capacity.toNat-count.toNat),
    ∃ n es, runM X86.fetch Observer.standard n u s = some (expected,es) ∧
      ∀ e ∈ es,
        (((e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧
          e.addr ∈ if e.isStore then stores else [s.reg 7,s.reg 7+8,s.reg 7+16])) ∧ (e.rip-base).toNat < 518) ∨
        (((e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧
          if e.isStore then e.addr = entered.reg 7+16 else e.addr ∈ [entered.reg 7+16,entered.reg 7+8,entered.reg 4])) ∧
          (e.rip-(base+992)).toNat < 24) :=
  @ProcessorCloneReserve.result
