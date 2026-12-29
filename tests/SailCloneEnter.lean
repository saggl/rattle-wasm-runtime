-- SPDX-License-Identifier: Apache-2.0
import SailReturn
import ProcessorCloneEnter
noncomputable section
namespace SailCloneEnter
open Isa Isa.Core ProcessorCloneEnter
open ProcessorCopy (bs)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write
abbrev img : Image := ProcessorRun.image bs

theorem result (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St)
    (loaded : img.In base s.mem) (pc : s.rip = base)
    (room : StackRoom s) (descriptor : DescriptorSeparate s) (code : Separate base s)
    (relation : SailX86.Rel T s σ) (pages : SailX86.Pages T img base)
    (features : ∀ a, (a-base).toNat < bs.length → SailX86.Has σ s.mem a)
    (reads : ∀ a ∈ [s.reg 7,s.reg 7+8,s.reg 7+16], ∀ j < 8, T.can (·.r) (a+BitVec.ofNat 64 j))
    (writes : ∀ a ∈ addresses s, ∀ j < 8, T.can (·.w) (a+BitVec.ofNat 64 j)) :
    ∃ τ es, SailX86.Goes T Observer.standard img base s.mem (Access s) s σ es (output base s) τ ∧
      SailX86.Rel T (output base s) τ := by
  have allowed e (h : Access s e) : SailX86.Allowed T e := by
    intro j hj
    rcases h with ⟨zero,_⟩ | ⟨size,addr⟩
    · omega
    · rw [size] at hj
      cases st : e.isStore
      · simp only [st,Bool.false_eq_true,↓reduceIte] at addr
        exact reads e.addr addr j hj
      · simp only [st,↓reduceIte] at addr
        exact writes e.addr addr j hj
  have runs u : ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      (out = output base s ∧ ∀ e ∈ es, img.Runs base e) ∧
      ∀ e ∈ es, Access s e ∧ img.Runs base e := by
    obtain ⟨n,es,ran,safe⟩ := ProcessorCloneEnter.enters base s u loaded pc room descriptor code
    exact ⟨n,output base s,es,ran,⟨rfl,fun e he => (safe e he).2⟩,safe⟩
  obtain ⟨τ,out,es,goes,answer,_⟩ := SailX86.carry SailX86.walks
    (by decide : .accessMask ∈ Observer.standard) relation pages allowed runs
    (fun _ _ q e he _ => features e.rip (q.2 e he))
  rw [answer] at goes
  exact ⟨τ,es,goes,SailReturn.related goes⟩

theorem hosted (base : W) (s : State)
    (loaded : img.In base s.mem) (pc : s.rip = base) (descriptor : DescriptorSeparate s)
    (codeRoom : base.toNat+bs.length+14 ≤ 2^21)
    (readRoom : (s.reg 7).toNat+24 ≤ 2^22)
    (stackRoom : 2^21+160 ≤ (s.reg 4).toNat ∧ (s.reg 4).toNat ≤ 2^22)
    (limit : (s.reg 15).toNat ≤ (s.reg 4).toNat-152)
    (flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (mxcsr : (s.reg Loc.mxcsr).toNat < 2^16) :
    ∃ T σ τ es, SailX86.Rel T s σ ∧ SailX86.Pages T img base ∧
      SailX86.Goes T Observer.standard img base s.mem (Access s) s σ es (output base s) τ ∧
      SailX86.Rel T (output base s) τ := by
  obtain ⟨T,σ,relation,pages,features,allowed⟩ := SailX86.hosted (I := img) (base := base) codeRoom s flags mxcsr
  have readSpan k (small : k ≤ 16) : (s.reg 7+BitVec.ofNat 64 k).toNat+8 ≤ 2^22 := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have readBounds a (ha : a ∈ [s.reg 7,s.reg 7+8,s.reg 7+16]) : a.toNat+8 ≤ 2^22 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl
    · omega
    · exact readSpan 8 (by decide)
    · exact readSpan 16 (by decide)
  have stackSpan k (lo : 8 ≤ k) (hi : k ≤ 160) :
      2^21 ≤ (s.reg 4-BitVec.ofNat 64 k).toNat ∧ (s.reg 4-BitVec.ofNat 64 k).toNat+8 ≤ 2^22 := by
    rw [BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  have stackBounds a (ha : a ∈ addresses s) : 2^21 ≤ a.toNat ∧ a.toNat+8 ≤ 2^22 := by
    simp only [addresses,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact stackSpan 8 (by decide) (by decide)
    · exact stackSpan 16 (by decide) (by decide)
    · exact stackSpan 24 (by decide) (by decide)
    · exact stackSpan 152 (by decide) (by decide)
    · exact stackSpan 144 (by decide) (by decide)
    · exact stackSpan 136 (by decide) (by decide)
    · exact stackSpan 120 (by decide) (by decide)
    · exact stackSpan 112 (by decide) (by decide)
    · exact stackSpan 104 (by decide) (by decide)
    · exact stackSpan 160 (by decide) (by decide)
  have reads (a : W) (ha : a ∈ [s.reg 7,s.reg 7+8,s.reg 7+16]) j (hj : j < 8) : T.can (·.r) (a+BitVec.ofNat 64 j) := by
    have bound : a.toNat+8 ≤ 2^22 := readBounds a ha
    exact allowed ⟨0,a,8,false,[]⟩ (Or.inr ⟨bound,by simp⟩) j hj
  have writes (a : W) (ha : a ∈ addresses s) j (hj : j < 8) : T.can (·.w) (a+BitVec.ofNat 64 j) := by
    obtain ⟨lo,hi⟩ := stackBounds a ha
    exact allowed ⟨0,a,8,true,[]⟩ (Or.inr ⟨hi,by simpa using lo⟩) j hj
  have room : StackRoom s := ⟨by omega,by omega,limit⟩
  have code : Separate base s := by
    intro a ha i hi
    obtain ⟨lower,upper⟩ := stackBounds a ha
    change i < 518 at hi
    change base.toNat+518+14 ≤ 2^21 at codeRoom
    rw [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat]
    have := a.isLt
    omega
  obtain ⟨τ,es,goes,related⟩ := result base s T σ loaded pc room descriptor code relation pages
    (fun a _ => features a) reads writes
  exact ⟨T,σ,τ,es,relation,pages,goes,related⟩

#print axioms result
#print axioms hosted
end SailCloneEnter
