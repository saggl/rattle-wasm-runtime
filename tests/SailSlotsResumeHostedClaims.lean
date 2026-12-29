-- SPDX-License-Identifier: Apache-2.0
import SailSlots
open Isa Isa.Core ProcessorSlots
attribute [local irreducible] resumeOutput ResumeSeparate descriptor Mem.word Mem.write BitVec.add BitVec.sub
  SailX86.Has SailX86.Setup.can Nat.add

example : ∀ (base : W) (s : State)
    (_loaded : (ProcessorRun.image bs).In base s.mem) (_pc : s.rip = base+126)
    (_stack : ResumeSeparate s)
    (_codeRoom : base.toNat + 177 + 14 ≤ 2^21)
    (_readRoom : ∀ a ∈ [s.reg 4+32,s.reg 4+16,s.reg 4+24,descriptor s+16,s.reg 4+40], a.toNat+8 ≤ 2^22)
    (_writeRoom : ∀ a ∈ [descriptor s,descriptor s+8,descriptor s+16], 2^21 ≤ a.toNat ∧ a.toNat+8 ≤ 2^22)
    (_flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (_mxcsr : (s.reg Loc.mxcsr).toNat < 2^16),
    ∃ T σ τ es, SailX86.Rel T s σ ∧
      (∀ k < 177+14, T.can (·.r) (base+BitVec.ofNat 64 k) ∧ T.can (·.x) (base+BitVec.ofNat 64 k)) ∧
      SailX86.Goes T Observer.standard (ProcessorRun.image bs) base s.mem
        (fun e => ((e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧
          e.addr ∈ if e.isStore then [descriptor s,descriptor s+8,descriptor s+16]
            else [s.reg 4+32,s.reg 4+16,s.reg 4+24,descriptor s+16,s.reg 4+40])) ∧
          (e.rip-base).toNat ∈ [126,131,136,139,144,148,153,156,19,23])
        s σ es (resumeOutput s) τ ∧ SailX86.Rel T (resumeOutput s) τ :=
  @SailSlots.resumes_hosted
