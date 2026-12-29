-- SPDX-License-Identifier: Apache-2.0
-- Stack separation and exact final state are expanded in ProcessorSlotsResumeClaims.
import SailSlots
open Isa Isa.Core ProcessorSlots
attribute [local irreducible] resumeOutput ResumeSeparate descriptor Mem.word Mem.write BitVec.add BitVec.sub
  SailX86.Has SailX86.Setup.can

example : ∀ (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St)
    (_loaded : (ProcessorRun.image bs).In base s.mem) (_pc : s.rip = base+126)
    (_stack : ResumeSeparate s)
    (_code : ∀ a ∈ [descriptor s,descriptor s+8,descriptor s+16], ∀ k < 177,
      8 ≤ (base+BitVec.ofNat 64 k-a).toNat)
    (_relation : SailX86.Rel T s σ)
    (_pages : ∀ k < 177+14, T.can (·.r) (base+BitVec.ofNat 64 k) ∧ T.can (·.x) (base+BitVec.ofNat 64 k))
    (_features : ∀ a, (a-base).toNat ∈ [126,131,136,139,144,148,153,156,19,23] → SailX86.Has σ s.mem a)
    (_reads : ∀ a ∈ [s.reg 4+32,s.reg 4+16,s.reg 4+24,descriptor s+16,s.reg 4+40],
      ∀ j < 8, T.can (·.r) (a+BitVec.ofNat 64 j))
    (_writes : ∀ a ∈ [descriptor s,descriptor s+8,descriptor s+16],
      ∀ j < 8, T.can (·.w) (a+BitVec.ofNat 64 j)),
    ∃ τ es, SailX86.Goes T Observer.standard (ProcessorRun.image bs) base s.mem
      (fun e => ((e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧
        e.addr ∈ if e.isStore then [descriptor s,descriptor s+8,descriptor s+16]
          else [s.reg 4+32,s.reg 4+16,s.reg 4+24,descriptor s+16,s.reg 4+40])) ∧
        (e.rip-base).toNat ∈ [126,131,136,139,144,148,153,156,19,23])
      s σ es (resumeOutput s) τ ∧ SailX86.Rel T (resumeOutput s) τ :=
  @SailSlots.resumes
