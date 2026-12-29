-- SPDX-License-Identifier: Apache-2.0
import SailReturn
import ProcessorResize

noncomputable section
namespace SailResize
open Isa Isa.Core ProcessorResize

abbrev Reads := SailReturn.Reads

def Outcome (s out : State) : Prop :=
  out.reg 0 = 1 ∧ out.reg 2 = 0 ∧
  out.rip = s.mem.word (s.reg 4) 8 0 ∧ out.reg 4 = s.reg 4+8 ∧
  out.mem = s.mem ∧
  (∀ l, l ∉ [0,2,4,10,16,17,18,19] → out.reg l = s.reg l)

private theorem runs (base : W) (s : State)
    (invalid : 2^63 ≤ (s.reg 1).toNat ∨ 2^63 ≤ (s.reg 1).toNat*(s.reg 8).toNat)
    (loaded : img.In base s.mem) (pc : s.rip = base)
    (codeRoom : base.toNat + bs.length ≤ 2^64)
    (stackRoom : (s.reg 4).toNat + 8 ≤ 2^64) (u : Nat → Loc → W) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      Outcome s out ∧ ∀ e ∈ es, Reads s e ∧ img.Runs base e := by
  obtain ⟨n,out,es,ran,tag,value,ret,sp,mem,regs,safe,inside⟩ :=
    ProcessorResize.rejects base s u invalid loaded pc codeRoom stackRoom
  exact ⟨n,out,es,ran,⟨tag,value,ret,sp,mem,regs⟩,fun e he => ⟨safe e he,inside e he⟩⟩

theorem result (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St)
    (invalid : 2^63 ≤ (s.reg 1).toNat ∨ 2^63 ≤ (s.reg 1).toNat*(s.reg 8).toNat)
    (loaded : img.In base s.mem) (pc : s.rip = base)
    (codeRoom : base.toNat + bs.length ≤ 2^64)
    (stackRoom : (s.reg 4).toNat + 8 ≤ 2^64)
    (relation : SailX86.Rel T s σ)
    (pages : SailX86.Pages T img base)
    (features : ∀ a, (a-base).toNat < bs.length → SailX86.Has σ s.mem a)
    (stack : ∀ a, (s.reg 4).toNat ≤ a.toNat → a.toNat < (s.reg 4).toNat+8 → T.can (·.r) a) :
    ∃ τ out es, SailX86.Goes T Observer.standard img base s.mem (Reads s) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Outcome s out :=
  SailReturn.result img base s (Outcome s) T σ stackRoom relation pages features stack
    (runs base s invalid loaded pc codeRoom stackRoom)

-- A concrete model witness shows the system premises are satisfiable.
-- This is a Sail construction, not an ELF loader or physical-machine proof.
theorem hosted (base : W) (s : State)
    (invalid : 2^63 ≤ (s.reg 1).toNat ∨ 2^63 ≤ (s.reg 1).toNat*(s.reg 8).toNat)
    (loaded : img.In base s.mem) (pc : s.rip = base)
    (codeRoom : base.toNat + bs.length + 14 ≤ 2^21)
    (stackRoom : (s.reg 4).toNat + 8 ≤ 2^22)
    (flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (mxcsr : (s.reg Loc.mxcsr).toNat < 2^16) :
    ∃ T σ τ out es, SailX86.Rel T s σ ∧ SailX86.Pages T img base ∧
      SailX86.Goes T Observer.standard img base s.mem (Reads s) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Outcome s out :=
  SailReturn.hosted img base s (Outcome s) codeRoom stackRoom flags mxcsr
    (runs base s invalid loaded pc (by omega) (by omega))

#print axioms result
#print axioms hosted
end SailResize
