-- SPDX-License-Identifier: Apache-2.0
import SailReturn
import ProcessorCopyFinish
noncomputable section
namespace SailCopyFinish
open Isa Isa.Core ProcessorCopyFinish
open ProcessorCopy (bs tail)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write
abbrev img : Image := ProcessorRun.image bs

theorem result (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St)
    (lo : 8 ≤ (s.reg 0).toNat) (hi : (s.reg 0).toNat ≤ 16)
    (loaded : img.In base s.mem) (pc : s.rip = base+157)
    (code : ProcessorCopy.Separate base s) (stack : StackSeparate s)
    (relation : SailX86.Rel T s σ) (pages : SailX86.Pages T img base)
    (features : ∀ a, (a-base).toNat < bs.length → SailX86.Has σ s.mem a)
    (reads : ∀ a ∈ [s.reg 3,tail s+s.reg 3], ∀ j < 8, T.can (·.r) (a+BitVec.ofNat 64 j))
    (stackReads : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152],
      ∀ j < 8, T.can (·.r) (a+BitVec.ofNat 64 j))
    (writes : ∀ a ∈ [s.reg 1,tail s+s.reg 1], ∀ j < 8, T.can (·.w) (a+BitVec.ofNat 64 j)) :
    ∃ τ out es, SailX86.Goes T Observer.standard img base s.mem (Access s) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Outcome base s out := by
  have allowed e (h : Access s e) : SailX86.Allowed T e := by
    intro j hj
    rcases h with copy | ret
    · rcases copy with ⟨zero,_⟩ | ⟨size,addr⟩
      · omega
      · cases st : e.isStore
        · rw [st] at addr
          exact reads e.addr addr j (by omega)
        · rw [st] at addr
          exact writes e.addr addr j (by omega)
    · obtain ⟨store,zero | ⟨size,addr⟩⟩ := ret
      · omega
      · simp only [store]
        exact stackReads e.addr addr j (by omega)
  have runs u : ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      (Outcome base s out ∧ ∀ e ∈ es, img.Runs base e) ∧
      ∀ e ∈ es, Access s e ∧ img.Runs base e := by
    obtain ⟨n,out,es,ran,answer,safe⟩ := ProcessorCopyFinish.result base s u lo hi loaded pc code stack
    exact ⟨n,out,es,ran,⟨answer,fun e he => (safe e he).2⟩,safe⟩
  obtain ⟨τ,out,es,goes,answer,_⟩ := SailX86.carry SailX86.walks
    (by decide : .accessMask ∈ Observer.standard) relation pages allowed runs
    (fun _ _ q e he _ => features e.rip (q.2 e he))
  exact ⟨τ,out,es,goes,SailReturn.related goes,answer⟩

theorem hosted (base : W) (s : State)
    (lo : 8 ≤ (s.reg 0).toNat) (hi : (s.reg 0).toNat ≤ 16)
    (loaded : img.In base s.mem) (pc : s.rip = base+157) (stack : StackSeparate s)
    (codeRoom : base.toNat + bs.length + 14 ≤ 2^21)
    (readRoom : ∀ a ∈ [s.reg 3,tail s+s.reg 3], a.toNat+8 ≤ 2^22)
    (stackRoom : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152], a.toNat+8 ≤ 2^22)
    (writeRoom : ∀ a ∈ [s.reg 1,tail s+s.reg 1], 2^21 ≤ a.toNat ∧ a.toNat+8 ≤ 2^22)
    (flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (mxcsr : (s.reg Loc.mxcsr).toNat < 2^16) :
    ∃ T σ τ out es, SailX86.Rel T s σ ∧ SailX86.Pages T img base ∧
      SailX86.Goes T Observer.standard img base s.mem (Access s) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Outcome base s out := by
  obtain ⟨T,σ,relation,pages,features,allowed⟩ := SailX86.hosted (I := img) (base := base) codeRoom s flags mxcsr
  have readable a (room : a.toNat+8 ≤ 2^22) j (hj : j < 8) : T.can (·.r) (a+BitVec.ofNat 64 j) := by
    have bound : (a+BitVec.ofNat 64 j).toNat+1 ≤ 2^22 := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    have h := allowed ⟨0,a+BitVec.ofNat 64 j,1,false,[]⟩ (Or.inr ⟨bound,by simp⟩) 0 (by simp)
    simpa using h
  have writes a (ha : a ∈ [s.reg 1,tail s+s.reg 1]) j (hj : j < 8) : T.can (·.w) (a+BitVec.ofNat 64 j) := by
    have bound : (a+BitVec.ofNat 64 j).toNat+1 ≤ 2^22 ∧ 2^21 ≤ (a+BitVec.ofNat 64 j).toNat := by
      have := writeRoom a ha
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    have h := allowed ⟨0,a+BitVec.ofNat 64 j,1,true,[]⟩ (Or.inr ⟨bound.1,by simpa using bound.2⟩) 0 (by simp)
    simpa using h
  have code : ProcessorCopy.Separate base s := by
    intro a ha i hi
    have := writeRoom a ha
    rw [BitVec.toNat_sub,BitVec.toNat_add base (BitVec.ofNat 64 i),BitVec.toNat_ofNat]
    change i < 518 at hi
    change base.toNat+518+14 ≤ 2^21 at codeRoom
    omega
  obtain ⟨τ,out,es,goes,related,answer⟩ := result base s T σ lo hi loaded pc code stack relation pages
    (fun a _ => features a) (fun a ha => readable a (readRoom a ha))
    (fun a ha => readable a (stackRoom a ha)) writes
  exact ⟨T,σ,τ,out,es,relation,pages,goes,related,answer⟩

#print axioms result
#print axioms hosted
end SailCopyFinish
