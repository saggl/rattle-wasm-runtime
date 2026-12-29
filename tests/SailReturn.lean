-- SPDX-License-Identifier: Apache-2.0
import SailX86.Closing

noncomputable section
namespace SailReturn
open Isa Isa.Core

-- Leaf routines below read only their eight-byte return slot. Zero-size
-- events retain the independent processor model's safety convention.
def Reads (s : State) (e : Event) : Prop := e.size = 0 ∨
  (e.isStore = false ∧ (s.reg 4).toNat ≤ e.addr.toNat ∧ e.addr.toNat+e.size ≤ (s.reg 4).toNat+8)

theorem related (g : SailX86.Goes T o I base code F s σ es out τ) :
    SailX86.Rel T out τ := by
  induction g with
  | done r => exact r
  | more _ _ _ _ _ _ _ _ _ ih => exact ih

-- All processor choices must establish Q. Sail selects the matching choice;
-- instruction membership bounds the feature premise to the loaded image.
theorem result (I : Image) (base : W) (s : State) (Q : State → Prop)
    (T : SailX86.Setup) (σ : SailX86.St)
    (stackRoom : (s.reg 4).toNat + 8 ≤ 2^64)
    (relation : SailX86.Rel T s σ) (pages : SailX86.Pages T I base)
    (features : ∀ a, (a-base).toNat < I.bytes.length → SailX86.Has σ s.mem a)
    (stack : ∀ a, (s.reg 4).toNat ≤ a.toNat → a.toNat < (s.reg 4).toNat+8 → T.can (·.r) a)
    (runs : ∀ u, ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      Q out ∧ ∀ e ∈ es, Reads s e ∧ I.Runs base e) :
    ∃ τ out es, SailX86.Goes T Observer.standard I base s.mem (Reads s) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Q out := by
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
  have steps (u : Nat → Loc → W) :
      ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
        (Q out ∧ ∀ e ∈ es, I.Runs base e) ∧
        ∀ e ∈ es, Reads s e ∧ I.Runs base e := by
    obtain ⟨n,out,es,ran,answer,safe⟩ := runs u
    exact ⟨n,out,es,ran,⟨answer,fun e he => (safe e he).2⟩,safe⟩
  obtain ⟨τ,out,es,goes,answer,_⟩ :=
    SailX86.carry SailX86.walks (by decide : .accessMask ∈ Observer.standard)
      relation pages allowed steps (fun _ _ q e he _ => features e.rip (q.2 e he))
  exact ⟨τ,out,es,goes,related goes,answer⟩

-- This constructs a Sail model, not an ELF loader or physical machine.
theorem hosted (I : Image) (base : W) (s : State) (Q : State → Prop)
    (codeRoom : base.toNat + I.bytes.length + 14 ≤ 2^21)
    (stackRoom : (s.reg 4).toNat + 8 ≤ 2^22)
    (flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (mxcsr : (s.reg Loc.mxcsr).toNat < 2^16)
    (runs : ∀ u, ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      Q out ∧ ∀ e ∈ es, Reads s e ∧ I.Runs base e) :
    ∃ T σ τ out es, SailX86.Rel T s σ ∧ SailX86.Pages T I base ∧
      SailX86.Goes T Observer.standard I base s.mem (Reads s) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Q out := by
  obtain ⟨T,σ,relation,pages,features,allowed⟩ :=
    SailX86.hosted (I := I) codeRoom s flags mxcsr
  have stack (a : W) (_lo : (s.reg 4).toNat ≤ a.toNat)
      (hi : a.toNat < (s.reg 4).toNat+8) : T.can (·.r) a := by
    have bound : a.toNat + 1 ≤ 2^22 := by omega
    have h := allowed ⟨0,a,1,false,[]⟩ (Or.inr ⟨bound,by simp⟩) 0 (by simp)
    simpa using h
  obtain ⟨τ,out,es,goes,related,answer⟩ :=
    result I base s Q T σ (by omega) relation pages (fun a _ => features a) stack runs
  exact ⟨T,σ,τ,out,es,relation,pages,goes,related,answer⟩

end SailReturn
