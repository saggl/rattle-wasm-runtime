-- SPDX-License-Identifier: Apache-2.0
-- Expanded byte-execution contract; no callee contract is assumed.
import ProcessorCall
open Isa Isa.Core ProcessorCall
attribute [local irreducible] Mem.word Mem.write BitVec.add BitVec.sub BitVec.neg

example : ∀ (base : W) (s : State) (u : Nat → Loc → W)
    (_loaded : (ProcessorRun.image bs).In base s.mem) (_pc : s.rip = base+74)
    (_separate : ∀ a ∈ [s.reg 4+120,s.reg 4+128,s.reg 4+56,s.reg 4+64,s.reg 4+72],
      ∀ k < 117, 8 ≤ (base+BitVec.ofNat 64 k-a).toNat),
    let memory := let sp := s.reg 4
    let m := s.mem.write (sp+120) 8 [s.reg 2]
    let m := m.write (sp+128) 8 [s.reg 6]
    let m := m.write (sp+56) 8 [s.reg 7]
    let m := m.write (sp+64) 8 [s.reg 8]
    m.write (sp+72) 8 [s.reg 9]
    let out : State := {
      reg := setAll (setAll s.reg [(5,s.reg 1),(1,s.reg 0)])
        [(16,Op.eval (.borrow 32) (W.ext (s.reg 0) 0 32) 1 0),
         (19,Op.eval (.ovfSub 32) (W.ext (s.reg 0) 0 32) 1 0),
         (17,W.ofBool (W.ext (W.ext (s.reg 0) 0 32-1) 0 32 = 0)),
         (18,W.ext (W.ext (s.reg 0) 0 32-1) 31 1)]
      mem := memory
      rip := if (s.reg 0).toNat % 2^32 = 1 then base+117 else base+279}
    ∃ n es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      ∀ e ∈ es, ((e.size = 0 ∧ e.isStore = false) ∨
          (e.size = 8 ∧ e.addr ∈ if e.isStore then [s.reg 4+120,s.reg 4+128,s.reg 4+56,s.reg 4+64,s.reg 4+72] else ([] : List W))) ∧
            (e.rip-base).toNat < 117 :=
  @ProcessorCall.resumes
