-- SPDX-License-Identifier: Apache-2.0
import SailReturn
import ProcessorCopyReturn
noncomputable section
namespace SailCopyReturn
open Isa Isa.Core ProcessorCopyReturn
open ProcessorCopy (bs)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write
abbrev img : Image := ProcessorRun.image bs

theorem result (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St)
    (loaded : img.In base s.mem) (pc : s.rip = base+300)
    (relation : SailX86.Rel T s σ) (pages : SailX86.Pages T img base)
    (features : ∀ a, (a-base).toNat < bs.length → SailX86.Has σ s.mem a)
    (reads : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152],
      ∀ j < 8, T.can (·.r) (a+BitVec.ofNat 64 j)) :
    ∃ τ out es, SailX86.Goes T Observer.standard img base s.mem (Access s) s σ es out τ ∧
      SailX86.Rel T out τ ∧ out = output s := by
  have allowed e (h : Access s e) : SailX86.Allowed T e := by
    intro j hj
    obtain ⟨store,zero | ⟨size,addr⟩⟩ := h
    · omega
    · simp only [store]
      exact reads e.addr addr j (by omega)
  have runs u : ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      (out = output s ∧ ∀ e ∈ es, img.Runs base e) ∧
      ∀ e ∈ es, Access s e ∧ img.Runs base e := by
    obtain ⟨n,es,ran,safe⟩ := ProcessorCopyReturn.result base s u loaded pc
    exact ⟨n,output s,es,ran,⟨rfl,fun e he => (safe e he).2⟩,safe⟩
  obtain ⟨τ,out,es,goes,answer,_⟩ := SailX86.carry SailX86.walks
    (by decide : .accessMask ∈ Observer.standard) relation pages allowed runs
    (fun _ _ q e he _ => features e.rip (q.2 e he))
  exact ⟨τ,out,es,goes,SailReturn.related goes,answer⟩

theorem hosted (base : W) (s : State)
    (loaded : img.In base s.mem) (pc : s.rip = base+300)
    (codeRoom : base.toNat + bs.length + 14 ≤ 2^21)
    (readRoom : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152], a.toNat+8 ≤ 2^22)
    (flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (mxcsr : (s.reg Loc.mxcsr).toNat < 2^16) :
    ∃ T σ τ out es, SailX86.Rel T s σ ∧ SailX86.Pages T img base ∧
      SailX86.Goes T Observer.standard img base s.mem (Access s) s σ es out τ ∧
      SailX86.Rel T out τ ∧ out = output s := by
  obtain ⟨T,σ,relation,pages,features,allowed⟩ := SailX86.hosted (I := img) (base := base) codeRoom s flags mxcsr
  have reads a (ha : a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152]) j (hj : j < 8) :
      T.can (·.r) (a+BitVec.ofNat 64 j) := by
    have bound : (a+BitVec.ofNat 64 j).toNat+1 ≤ 2^22 := by
      have := readRoom a ha
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    have h := allowed ⟨0,a+BitVec.ofNat 64 j,1,false,[]⟩ (Or.inr ⟨bound,by simp⟩) 0 (by simp)
    simpa using h
  obtain ⟨τ,out,es,goes,related,answer⟩ := result base s T σ loaded pc relation pages (fun a _ => features a) reads
  exact ⟨T,σ,τ,out,es,relation,pages,goes,related,answer⟩

#print axioms result
#print axioms hosted
end SailCopyReturn
