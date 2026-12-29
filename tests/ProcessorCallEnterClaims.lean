-- SPDX-License-Identifier: Apache-2.0
-- Expanded byte-execution contract; no callee contract is assumed.
import ProcessorCall
open Isa Isa.Core ProcessorCall
attribute [local irreducible] Mem.word Mem.write BitVec.add BitVec.sub BitVec.neg

example : ∀ (base : W) (s : State) (u : Nat → Loc → W)
    (_loaded : (ProcessorRun.image bs).In base s.mem) (_pc : s.rip = base)
    (_separate : ∀ a ∈ [s.reg 4+296,s.reg 4+304,s.reg 4+312,s.reg 4,s.reg 4+8,s.reg 4-8],
      ∀ k < 117, 8 ≤ (base+BitVec.ofNat 64 k-a).toNat),
    let memory := let sp := s.reg 4
    let m := s.mem.write (sp+296) 8 [s.mem.word (sp+56) 8 0]
    let m := m.write (sp+304) 8 [s.mem.word (sp+64) 8 0]
    let m := m.write (sp+312) 8 [s.mem.word (sp+72) 8 0]
    let m := m.write (sp+0) 8 [s.reg 3]
    let m := m.write (sp+8) 8 [sp+296]
    m.write (sp-8) 8 [base+74]
    let out : State := {
      reg := setAll s.reg [(0,s.reg 4+296),(2,s.reg 7),(4,s.reg 4-8),
          (6,s.mem.word (s.reg 4+24) 8 0),(7,s.mem.word (s.reg 4+16) 8 0),
          (11,s.mem.word (s.reg 4+72) 8 0)]
      mem := memory
      rip := base+(-34980)}
    ∃ n es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      ∀ e ∈ es, ((e.size = 0 ∧ e.isStore = false) ∨
          (e.size = 8 ∧ e.addr ∈ if e.isStore then [s.reg 4+296,s.reg 4+304,s.reg 4+312,s.reg 4,s.reg 4+8,s.reg 4-8] else [s.reg 4+56,s.reg 4+64,s.reg 4+72,s.reg 4+24,s.reg 4+16])) ∧
            (e.rip-base).toNat < 117 :=
  @ProcessorCall.enters
