-- SPDX-License-Identifier: Apache-2.0
import SailReturn
import ProcessorCopyLoop
noncomputable section
namespace SailCopyLoop
open Isa Isa.Core ProcessorCopyLoop ProcessorCopyLoopMachine
open ProcessorCopy (bs)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write
abbrev img : Image := ProcessorRun.image bs

theorem result (base : W) (s : State) (n : Nat) (T : SailX86.Setup) (σ : SailX86.St)
    (loaded : img.In base s.mem) (pc : s.rip = base+408)
    (positive : 0 < n) (bound : (s.reg 0).toNat+64*n < 2^64)
    (before : (s.reg 0).toNat+64*(n-1) < (s.reg 2).toNat)
    (stop : (s.reg 2).toNat ≤ (s.reg 0).toNat+64*n)
    (apart : Separate s n) (code : CodeSeparate base s n)
    (relation : SailX86.Rel T s σ) (pages : SailX86.Pages T img base)
    (features : ∀ a, (a-base).toNat < bs.length → SailX86.Has σ s.mem a)
    (reads : ∀ j < 64*n, T.can (·.r) (s.reg 0+s.reg 3+BitVec.ofNat 64 j))
    (writes : ∀ j < 64*n, T.can (·.w) (s.reg 0+s.reg 1+BitVec.ofNat 64 j)) :
    ∃ τ out es, SailX86.Goes T Observer.standard img base s.mem (Footprint s n) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Outcome base s n out := by
  have allowed e (h : Footprint s n e) : SailX86.Allowed T e := by
    intro j hj
    rcases h with ⟨zero,_⟩ | ⟨size,span⟩
    · omega
    · have address (p : W) : e.addr+BitVec.ofNat 64 j = p+BitVec.ofNat 64 ((e.addr-p).toNat+j) := by
        rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq,← BitVec.add_assoc,
          BitVec.add_comm p,BitVec.sub_add_cancel]
      cases st : e.isStore
      · simp only [st,Bool.false_eq_true,↓reduceIte] at span
        rw [address (s.reg 0+s.reg 3)]
        exact reads _ (by omega)
      · simp only [st,↓reduceIte] at span
        rw [address (s.reg 0+s.reg 1)]
        exact writes _ (by omega)
  have runs u : ∃ k out es, runM X86.fetch Observer.standard k u s = some (out,es) ∧
      (Outcome base s n out ∧ ∀ e ∈ es, img.Runs base e) ∧
      ∀ e ∈ es, Footprint s n e ∧ img.Runs base e := by
    obtain ⟨k,out,es,ran,answer,safe⟩ := ProcessorCopyLoop.result base s n u loaded pc positive bound before stop apart code
    exact ⟨k,out,es,ran,⟨answer,fun e he => (safe e he).2⟩,safe⟩
  obtain ⟨τ,out,es,goes,answer,_⟩ := SailX86.carry SailX86.walks
    (by decide : .accessMask ∈ Observer.standard) relation pages allowed runs
    (fun _ _ q e he _ => features e.rip (q.2 e he))
  exact ⟨τ,out,es,goes,SailReturn.related goes,answer⟩

theorem hosted (base : W) (s : State) (n : Nat)
    (loaded : img.In base s.mem) (pc : s.rip = base+408)
    (positive : 0 < n) (bound : (s.reg 0).toNat+64*n < 2^64)
    (before : (s.reg 0).toNat+64*(n-1) < (s.reg 2).toNat)
    (stop : (s.reg 2).toNat ≤ (s.reg 0).toNat+64*n) (apart : Separate s n)
    (codeRoom : base.toNat + bs.length + 14 ≤ 2^21)
    (readRoom : (s.reg 0+s.reg 3).toNat+64*n ≤ 2^22)
    (writeRoom : 2^21 ≤ (s.reg 0+s.reg 1).toNat ∧ (s.reg 0+s.reg 1).toNat+64*n ≤ 2^22)
    (flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (mxcsr : (s.reg Loc.mxcsr).toNat < 2^16) :
    ∃ T σ τ out es, SailX86.Rel T s σ ∧ SailX86.Pages T img base ∧
      SailX86.Goes T Observer.standard img base s.mem (Footprint s n) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Outcome base s n out := by
  obtain ⟨T,σ,relation,pages,features,allowed⟩ := SailX86.hosted (I := img) (base := base) codeRoom s flags mxcsr
  have reads j (hj : j < 64*n) : T.can (·.r) (s.reg 0+s.reg 3+BitVec.ofNat 64 j) := by
    have room : (s.reg 0+s.reg 3+BitVec.ofNat 64 j).toNat+1 ≤ 2^22 := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    have h := allowed ⟨0,s.reg 0+s.reg 3+BitVec.ofNat 64 j,1,false,[]⟩ (Or.inr ⟨room,by simp⟩) 0 (by simp)
    simpa using h
  have writes j (hj : j < 64*n) : T.can (·.w) (s.reg 0+s.reg 1+BitVec.ofNat 64 j) := by
    have room : (s.reg 0+s.reg 1+BitVec.ofNat 64 j).toNat+1 ≤ 2^22 ∧ 2^21 ≤ (s.reg 0+s.reg 1+BitVec.ofNat 64 j).toNat := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    have h := allowed ⟨0,s.reg 0+s.reg 1+BitVec.ofNat 64 j,1,true,[]⟩ (Or.inr ⟨room.1,by simpa using room.2⟩) 0 (by simp)
    simpa using h
  have code : CodeSeparate base s n := by
    intro i hiCode
    rw [BitVec.toNat_sub,BitVec.toNat_add base (BitVec.ofNat 64 i),BitVec.toNat_ofNat]
    change i < 518 at hiCode
    change base.toNat+518+14 ≤ 2^21 at codeRoom
    have := (s.reg 0+s.reg 1).isLt
    omega
  obtain ⟨τ,out,es,goes,related,answer⟩ := result base s n T σ loaded pc positive bound before stop apart code relation pages
    (fun a _ => features a) reads writes
  exact ⟨T,σ,τ,out,es,relation,pages,goes,related,answer⟩

#print axioms result
#print axioms hosted
end SailCopyLoop
