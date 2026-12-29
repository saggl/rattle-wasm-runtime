-- SPDX-License-Identifier: Apache-2.0
import SailX86.Closing
import ProcessorUnary

noncomputable section
namespace SailUnary
open Isa Isa.Core ProcessorUnary

def Reads (s : State) (e : Event) : Prop := e.size = 0 ∨
  (e.isStore = false ∧ (s.reg 4).toNat ≤ e.addr.toNat ∧ e.addr.toNat+e.size ≤ (s.reg 4).toNat+8)

def Outcome (s out : State) : Prop :=
  (match RuntimeUnary.unary_integer ((s.reg 7).toNat % 256) (s.reg 6).toNat with
   | none => out.reg 0 = 0
   | some v => out.reg 0 = 1 ∧ (out.reg 2).toNat = v) ∧
  out.rip = s.mem.word (s.reg 4) 8 0 ∧ out.reg 4 = s.reg 4+8 ∧
  out.mem = s.mem ∧
  (∀ l, l ∉ [0,1,2,4,7,8,9,11,16,17,18,19] → out.reg l = s.reg l)

theorem related (g : SailX86.Goes T o I base code F s σ es out τ) :
    SailX86.Rel T out τ := by
  induction g with
  | done r => exact r
  | more _ _ _ _ _ _ _ _ _ ih => exact ih

-- All processor choices satisfy the same result. Sail's correspondence
-- selects its matching choice; code membership bounds the feature premise.
theorem result (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St)
    (loaded : img.In base s.mem) (pc : s.rip = base)
    (codeRoom : base.toNat + bs.length ≤ 2^64)
    (stackRoom : (s.reg 4).toNat + 8 ≤ 2^64)
    (relation : SailX86.Rel T s σ)
    (pages : SailX86.Pages T img base)
    (features : ∀ a, (a-base).toNat < bs.length → SailX86.Has σ s.mem a)
    (stack : ∀ a, (s.reg 4).toNat ≤ a.toNat → a.toNat < (s.reg 4).toNat+8 → T.can (·.r) a) :
    ∃ τ out es, SailX86.Goes T Observer.standard img base s.mem (Reads s) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Outcome s out := by
  have allowed (e : Event) (h : Reads s e) : SailX86.Allowed T e := by
    intro j hj
    rcases h with zero | ⟨read,lo,hi⟩
    · omega
    rw [read]
    apply stack
    all_goals
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      have := e.addr.isLt
      omega
  have runs (u : Nat → Loc → W) :
      ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
        (Outcome s out ∧ ∀ e ∈ es, img.Runs base e) ∧
        ∀ e ∈ es, Reads s e ∧ img.Runs base e := by
    obtain ⟨n,out,es,ran,answer,ret,sp,mem,regs,safe,inside⟩ :=
      result_in_image base s u loaded pc codeRoom stackRoom
    exact ⟨n,out,es,ran,⟨⟨answer,ret,sp,mem,regs⟩,inside⟩,
      fun e he => ⟨safe e he,inside e he⟩⟩
  obtain ⟨τ,out,es,goes,answer,inside⟩ :=
    SailX86.carry SailX86.walks (by decide : .accessMask ∈ Observer.standard)
      relation pages allowed runs (fun _ _ q e he _ => features e.rip (q.2 e he))
  exact ⟨τ,out,es,goes,related goes,answer⟩

-- A concrete model witness shows the system premises are satisfiable.
-- This is a Sail construction, not an ELF loader or physical-machine proof.
theorem hosted (base : W) (s : State)
    (loaded : img.In base s.mem) (pc : s.rip = base)
    (codeRoom : base.toNat + bs.length + 14 ≤ 2^21)
    (stackRoom : (s.reg 4).toNat + 8 ≤ 2^22)
    (flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (mxcsr : (s.reg Loc.mxcsr).toNat < 2^16) :
    ∃ T σ τ out es, SailX86.Rel T s σ ∧ SailX86.Pages T img base ∧
      SailX86.Goes T Observer.standard img base s.mem (Reads s) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Outcome s out := by
  obtain ⟨T,σ,relation,pages,features,allowed⟩ :=
    SailX86.hosted (I := img) codeRoom s flags mxcsr
  have stack (a : W) (_lo : (s.reg 4).toNat ≤ a.toNat)
      (hi : a.toNat < (s.reg 4).toNat+8) : T.can (·.r) a := by
    have bound : a.toNat + 1 ≤ 2^22 := by omega
    have h := allowed ⟨0,a,1,false,[]⟩ (Or.inr ⟨bound,by simp⟩) 0 (by simp)
    simpa using h
  obtain ⟨τ,out,es,goes,related,answer⟩ :=
    result base s T σ loaded pc (by omega) (by omega) relation pages
      (fun a _ => features a) stack
  exact ⟨T,σ,τ,out,es,relation,pages,goes,related,answer⟩

#print axioms result
#print axioms hosted
end SailUnary
