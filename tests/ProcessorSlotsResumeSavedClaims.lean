-- SPDX-License-Identifier: Apache-2.0
import ProcessorSlots
open Isa Isa.Core ProcessorSlots
attribute [local irreducible] Mem.word Mem.write BitVec.add BitVec.sub
  entryOutput growthOutput growthWanted wanted

attribute [local irreducible] CountSeparate Saved ResumeSeparate ResumeCodeSeparate ResumeAccess ResumePC resumeOutput resizedCapacity

example : ∀ (base : W) (s returned : State) (u : Nat → Loc → W)
    (_sumFits : (s.mem.word (s.reg 7+16) 8 0).toNat+(s.reg 6).toNat < 2^64)
    (_sep : CountSeparate s) (_saved : Saved base s returned)
    (_loaded : (ProcessorRun.image bs).In base returned.mem) (_pc : returned.rip = base+126)
    (_reads : ResumeSeparate returned) (_code : ResumeCodeSeparate base returned),
    ∃ n es, runM X86.fetch Observer.standard n u returned = some (resumeOutput returned,es) ∧
      (∀ e ∈ es, ResumeAccess returned e ∧ ResumePC base e) ∧
      ((resumeOutput returned).mem.word (s.reg 7+16) 8 0).toNat =
        (s.mem.word (s.reg 7+16) 8 0).toNat+(s.reg 6).toNat ∧
      (s.mem.word (s.reg 7+16) 8 0).toNat+(s.reg 6).toNat ≤ (resizedCapacity returned).toNat ∧
      (resumeOutput returned).reg 4 = s.reg 4+8 ∧
      (resumeOutput returned).rip = s.mem.word (s.reg 4) 8 0 :=
  @ProcessorSlots.resumes_saved
