-- SPDX-License-Identifier: Apache-2.0
import ProcessorCopyReturn
open Isa Isa.Core ProcessorCopyReturn
open ProcessorCopy (bs)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write runM BitVec.add BitVec.sub Op.eval List.range List.flatMap

example : ∀ (base : W) (s : State) (u : Nat → Loc → W),
    let saved := setAll s.reg [(0,s.mem.word (s.reg 4+32) 8 0),
      (2,s.mem.word (s.reg 4+40) 8 0),(1,s.mem.word (s.reg 4+48) 8 0),
      (5,s.mem.word (s.reg 4+136) 8 0),(3,s.mem.word (s.reg 4+144) 8 0)]
    let cleared := (List.range 16).flatMap fun r => (List.range 6).map fun j => 32+8*r+(j+2)
    let expected : State :=
      {reg := fun l => if l = 4 then s.reg 4+160 else if l ∈ cleared then 0 else saved l
       mem := s.mem
       rip := s.mem.word (s.reg 4+152) 8 0}
    let footprint : Event → Prop := fun e => e.isStore = false ∧
      (e.size = 0 ∨ e.size = 8 ∧ e.addr ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152])
    ∀ (_image : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)
    (_pc : s.rip = base+300),
    ∃ n es, runM X86.fetch Observer.standard n u s = some (expected,es) ∧
      ∀ e ∈ es, footprint e ∧ (e.rip-base).toNat < 518 :=
  @ProcessorCopyReturn.result
