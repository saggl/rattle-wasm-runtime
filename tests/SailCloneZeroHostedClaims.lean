-- SPDX-License-Identifier: Apache-2.0
import SailCloneZero
open Isa Isa.Core
open ProcessorCopy (bs)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write runM BitVec.add BitVec.sub Op.eval

example : ∀ (base : W) (s : State) ,
    let pointer := s.mem.word (s.reg 7+0) 8 0
    let capacity := s.mem.word (s.reg 7+8) 8 0
    let count := s.mem.word (s.reg 7+16) 8 0
    let stores := [s.reg 4-8,s.reg 4-16,s.reg 4-24,s.reg 4-152,s.reg 4-144,s.reg 4-136,
      s.reg 4-120,s.reg 4-112,s.reg 4-104,s.reg 4-160]
    let m0 := ((s.mem.write (s.reg 4-8) 8 [s.reg 3]).write (s.reg 4-16) 8 [s.reg 5]).write (s.reg 4-24) 8 [s.reg 2]
    let m1 := (m0.write (s.reg 4-152) 8 [pointer]).write (s.reg 4-144) 8 [capacity]
    let m2 := (m1.write (s.reg 4-136) 8 [count]).write (s.reg 4-120) 8 [pointer]
    let m3 := (m2.write (s.reg 4-112) 8 [capacity]).write (s.reg 4-104) 8 [count]
    let frame := (m3.write (s.reg 4-160) 8 [base+83]).write (s.reg 4-104) 8 [count+s.reg 2]
    let expected : State :=
      {reg := fun l => if l = 4 then s.reg 4+8 else
          (if l ∈ (List.range 16).flatMap (fun r => (List.range 6).map (fun k => Loc.v r (k+2))) then 0 else
            setAll s.reg [(0,pointer),(1,count+s.reg 2),(2,capacity),(6,s.reg 2),
              (7,s.reg 4-120),(8,pointer),(16,0),(17,1),(18,0),(19,0)] l)
       mem := frame
       rip := s.mem.word (s.reg 4) 8 0}
    let readAddresses := [s.reg 7,s.reg 7+8,s.reg 7+16,s.reg 4-160,s.reg 4-120,s.reg 4-112,s.reg 4-104,s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4]
    let footprint : Event → Prop := fun e => (e.size = 0 ∧ e.isStore = false) ∨
      (e.size = 8 ∧ e.addr ∈ if e.isStore then stores else readAddresses)
    ∀ (_image : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)
    (_pc : s.rip = base)
    (_descriptor : ∀ a ∈ [s.reg 4-8,s.reg 4-16,s.reg 4-24], ∀ off ∈ [0,8,16], ∀ j < 8,
      8 ≤ (s.reg 7+BitVec.ofNat 64 off+BitVec.ofNat 64 j-a).toNat)
    (_slots : ∀ i v, ProcessorSlots.bs[i]? = some v → s.mem (base+992+BitVec.ofNat 64 i) = v)
    (_valid : count.toNat ≤ capacity.toNat) (_zero : s.reg 2 = 0)
    (_codeRoom : base.toNat+1169+14 ≤ 2^21)
    (_readRoom : (s.reg 7).toNat+24 ≤ 2^22)
    (_stackRoom : 2^21+160 ≤ (s.reg 4).toNat ∧ (s.reg 4).toNat+8 ≤ 2^22)
    (_limit : (s.reg 15).toNat ≤ (s.reg 4).toNat-152)
    (_flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (_mxcsr : (s.reg Loc.mxcsr).toNat < 2^16),
    ∃ T σ τ es, SailX86.Rel T s σ ∧
      (∀ i < 1169+14, T.can (·.r) (base+BitVec.ofNat 64 i) ∧ T.can (·.x) (base+BitVec.ofNat 64 i)) ∧
      SailX86.Goes T Observer.standard (ProcessorRun.image (s.mem.bytes base 1169)) base s.mem footprint s σ es expected τ ∧
      SailX86.Rel T expected τ :=
  @SailCloneZero.hosted
