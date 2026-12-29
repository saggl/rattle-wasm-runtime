-- SPDX-License-Identifier: Apache-2.0
import SailReturn
import ProcessorResizeEnter

noncomputable section
namespace SailResizeEnter
open Isa Isa.Core ProcessorResizeEnter

def Outcome (base : W) (s out : State) : Prop :=
  (out.reg 6).toNat = (s.reg 1).toNat*8 ∧ out.reg 2 = s.reg 9 ∧
  out.reg 7 = base-50992 ∧ out.rip = base-3872 ∧
  out.reg 4 = s.reg 4 ∧ out.mem = s.mem ∧
  (∀ l, l ∉ [0,1,2,6,7,10,16,17,18,19] → out.reg l = s.reg l)

private theorem runs (base : W) (s : State)
    (empty : s.reg 2 = 0) (size : s.reg 8 = 8)
    (positive : 0 < (s.reg 1).toNat) (fits : (s.reg 1).toNat < 2^60)
    (loaded : img.In base s.mem) (pc : s.rip = base)
    (codeRoom : base.toNat + bs.length ≤ 2^64) (u : Nat → Loc → W) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      (Outcome base s out ∧ ∀ e ∈ es, img.Runs base e) ∧
      ∀ e ∈ es, e.size = 0 ∧ img.Runs base e := by
  obtain ⟨n,out,es,ran,amount,align,heap,target,stack,mem,regs,safe⟩ :=
    ProcessorResizeEnter.enters base s u empty size positive fits loaded pc codeRoom
  exact ⟨n,out,es,ran,⟨⟨amount,align,heap,target,stack,mem,regs⟩,fun e he => (safe e he).2⟩,safe⟩

theorem result (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St)
    (empty : s.reg 2 = 0) (size : s.reg 8 = 8)
    (positive : 0 < (s.reg 1).toNat) (fits : (s.reg 1).toNat < 2^60)
    (loaded : img.In base s.mem) (pc : s.rip = base)
    (codeRoom : base.toNat + bs.length ≤ 2^64)
    (relation : SailX86.Rel T s σ) (pages : SailX86.Pages T img base)
    (features : ∀ a, (a-base).toNat < bs.length → SailX86.Has σ s.mem a) :
    ∃ τ out es, SailX86.Goes T Observer.standard img base s.mem (fun e => e.size = 0) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Outcome base s out := by
  have allowed e (h : e.size = 0) : SailX86.Allowed T e := by intro j hj; omega
  obtain ⟨τ,out,es,goes,answer,_⟩ :=
    SailX86.carry SailX86.walks (by decide : .accessMask ∈ Observer.standard)
      relation pages allowed (runs base s empty size positive fits loaded pc codeRoom)
      (fun _ _ q e he _ => features e.rip (q.2 e he))
  exact ⟨τ,out,es,goes,SailReturn.related goes,answer⟩

-- A model witness; it does not execute the heap or establish Linux process setup.
theorem hosted (base : W) (s : State)
    (empty : s.reg 2 = 0) (size : s.reg 8 = 8)
    (positive : 0 < (s.reg 1).toNat) (fits : (s.reg 1).toNat < 2^60)
    (loaded : img.In base s.mem) (pc : s.rip = base)
    (codeRoom : base.toNat + bs.length + 14 ≤ 2^21)
    (flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (mxcsr : (s.reg Loc.mxcsr).toNat < 2^16) :
    ∃ T σ τ out es, SailX86.Rel T s σ ∧ SailX86.Pages T img base ∧
      SailX86.Goes T Observer.standard img base s.mem (fun e => e.size = 0) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Outcome base s out := by
  obtain ⟨T,σ,relation,pages,features,_⟩ := SailX86.hosted (I := img) codeRoom s flags mxcsr
  obtain ⟨τ,out,es,goes,related,answer⟩ := result base s T σ empty size positive fits loaded pc
    (by omega) relation pages (fun a _ => features a)
  exact ⟨T,σ,τ,out,es,relation,pages,goes,related,answer⟩

#print axioms result
#print axioms hosted
end SailResizeEnter
