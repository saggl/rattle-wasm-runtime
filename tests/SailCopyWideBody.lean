-- SPDX-License-Identifier: Apache-2.0
import SailReturn
import ProcessorCopyWideBody
noncomputable section
namespace SailCopyWideBody
open Isa Isa.Core ProcessorCopyWideBody
open ProcessorCopy (bs)
open ProcessorCopyFinish (StackSeparate)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write
abbrev img : Image := ProcessorRun.image bs

theorem result (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St)
    (large : 128 < (s.reg 0).toNat) (apart : ProcessorCopyWide.Separate s)
    (loaded : img.In base s.mem) (pc : s.rip = base+131)
    (code : ProcessorCopyWide.CodeSeparate base s) (stack : StackSeparate s)
    (relation : SailX86.Rel T s σ) (pages : SailX86.Pages T img base)
    (features : ∀ a, (a-base).toNat < bs.length → SailX86.Has σ s.mem a)
    (reads : ∀ j < (s.reg 0).toNat, T.can (·.r) (s.reg 3+BitVec.ofNat 64 j))
    (stackReads : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152],
      ∀ j < 8, T.can (·.r) (a+BitVec.ofNat 64 j))
    (writes : ∀ j < (s.reg 0).toNat, T.can (·.w) (s.reg 1+BitVec.ofNat 64 j)) :
    ∃ τ out es, SailX86.Goes T Observer.standard img base s.mem (Access s) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Outcome base s out := by
  have allowed e (h : Access s e) : SailX86.Allowed T e := by
    intro j hj
    rcases h with copy | ret
    · rcases copy with ⟨zero,_⟩ | ⟨size,span⟩
      · omega
      · have address (p : W) : e.addr+BitVec.ofNat 64 j = p+BitVec.ofNat 64 ((e.addr-p).toNat+j) := by
          rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]
          bv_omega
        cases st : e.isStore
        · simp only [st,Bool.false_eq_true,↓reduceIte] at span
          rw [address (s.reg 3)]
          exact reads _ (by omega)
        · simp only [st,↓reduceIte] at span
          rw [address (s.reg 1)]
          exact writes _ (by omega)
    · obtain ⟨store,zero | ⟨size,addr⟩⟩ := ret
      · omega
      · simp only [store]
        exact stackReads e.addr addr j (by omega)
  have runs u : ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      (Outcome base s out ∧ ∀ e ∈ es, img.Runs base e) ∧
      ∀ e ∈ es, Access s e ∧ img.Runs base e := by
    obtain ⟨n,out,es,ran,answer,safe⟩ := ProcessorCopyWideBody.result base s u large apart loaded pc code stack
    exact ⟨n,out,es,ran,⟨answer,fun e he => (safe e he).2⟩,safe⟩
  obtain ⟨τ,out,es,goes,answer,_⟩ := SailX86.carry SailX86.walks
    (by decide : .accessMask ∈ Observer.standard) relation pages allowed runs
    (fun _ _ q e he _ => features e.rip (q.2 e he))
  exact ⟨τ,out,es,goes,SailReturn.related goes,answer⟩

theorem hosted (base : W) (s : State)
    (large : 128 < (s.reg 0).toNat) (apart : ProcessorCopyWide.Separate s)
    (loaded : img.In base s.mem) (pc : s.rip = base+131) (stack : StackSeparate s)
    (codeRoom : base.toNat + bs.length + 14 ≤ 2^21)
    (readRoom : (s.reg 3).toNat+(s.reg 0).toNat ≤ 2^22)
    (stackRoom : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152], a.toNat+8 ≤ 2^22)
    (writeRoom : 2^21 ≤ (s.reg 1).toNat ∧ (s.reg 1).toNat+(s.reg 0).toNat ≤ 2^22)
    (flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (mxcsr : (s.reg Loc.mxcsr).toNat < 2^16) :
    ∃ T σ τ out es, SailX86.Rel T s σ ∧ SailX86.Pages T img base ∧
      SailX86.Goes T Observer.standard img base s.mem (Access s) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Outcome base s out := by
  obtain ⟨T,σ,relation,pages,features,allowed⟩ := SailX86.hosted (I := img) (base := base) codeRoom s flags mxcsr
  have readable a n (room : a.toNat+n ≤ 2^22) j (hj : j < n) : T.can (·.r) (a+BitVec.ofNat 64 j) := by
    have bound : (a+BitVec.ofNat 64 j).toNat+1 ≤ 2^22 := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    have h := allowed ⟨0,a+BitVec.ofNat 64 j,1,false,[]⟩ (Or.inr ⟨bound,by simp⟩) 0 (by simp)
    simpa using h
  have writes j (hj : j < (s.reg 0).toNat) : T.can (·.w) (s.reg 1+BitVec.ofNat 64 j) := by
    have bound : (s.reg 1+BitVec.ofNat 64 j).toNat+1 ≤ 2^22 ∧ 2^21 ≤ (s.reg 1+BitVec.ofNat 64 j).toNat := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    have h := allowed ⟨0,s.reg 1+BitVec.ofNat 64 j,1,true,[]⟩ (Or.inr ⟨bound.1,by simpa using bound.2⟩) 0 (by simp)
    simpa using h
  have code : ProcessorCopyWide.CodeSeparate base s := by
    intro i hiCode
    rw [BitVec.toNat_sub,BitVec.toNat_add base (BitVec.ofNat 64 i),BitVec.toNat_ofNat]
    change i < 518 at hiCode
    change base.toNat+518+14 ≤ 2^21 at codeRoom
    omega
  obtain ⟨τ,out,es,goes,related,answer⟩ := result base s T σ large apart loaded pc code stack relation pages
    (fun a _ => features a) (readable _ _ readRoom)
    (fun a ha => readable a 8 (stackRoom a ha)) writes
  exact ⟨T,σ,τ,out,es,relation,pages,goes,related,answer⟩

#print axioms result
#print axioms hosted
end SailCopyWideBody
