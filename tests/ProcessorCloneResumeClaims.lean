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
    let p := s.mem.word (s.reg 4+32) 8 0
    let expected : State :=
      {reg := setAll s.reg [(0,n <<< (3 : Nat)),(1,s.reg 5*8+(p+0)),(7,p),
        (16,W.ext n 61 1),(17,W.ofBool (n <<< (3 : Nat)=0)),
        (18,W.ext (n <<< (3 : Nat)) 63 1),(19,u 7 19)],mem := s.mem,rip := base+131}
    ∀ (_image : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)
    (_pc : s.rip = base+83) (_accepted : n = q) (_nonzero : q ≠ 0),
    ∃ es, runM X86.fetch Observer.standard 10 u s = some (expected,es) ∧
      ∀ e ∈ es, (e.isStore = false ∧
        (e.size = 0 ∨ e.size = 8 ∧ e.addr ∈ [s.reg 4+48,s.reg 4+128,s.reg 4+32])) ∧
        (e.rip-base).toNat < 518 :=
  @ProcessorCloneResume.result
