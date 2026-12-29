-- SPDX-License-Identifier: Apache-2.0
import SailReturn
import ProcessorCopyLarge
noncomputable section
namespace SailCopyLarge
open Isa Isa.Core ProcessorCopyLarge
open ProcessorCopy (bs)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write

abbrev img : Image := ProcessorRun.image bs
def Outcome (base : W) (s out : State) : Prop :=
  out = output base s ∧ ∀ a, out.mem a = if (a-s.reg 1).toNat < (s.reg 0).toNat then
    s.mem (s.reg 3+(a-s.reg 1)) else s.mem a

-- The 64–128-byte path executes from +361 to continuation +300.
theorem result (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St)
    (lo : 64 ≤ (s.reg 0).toNat) (hi : (s.reg 0).toNat ≤ 128)
    (loaded : img.In base s.mem) (pc : s.rip = base+361) (code : Separate base s)
    (relation : SailX86.Rel T s σ) (pages : SailX86.Pages T img base)
    (features : ∀ a, (a-base).toNat < bs.length → SailX86.Has σ s.mem a)
    (reads : ∀ a ∈ [s.reg 3,s.reg 3+32,tail s+s.reg 3,tail s+(s.reg 3+32)], ∀ j < 32, T.can (·.r) (a+BitVec.ofNat 64 j))
    (writes : ∀ a ∈ [s.reg 1,s.reg 1+32,tail s+s.reg 1,tail s+(s.reg 1+32)], ∀ j < 32, T.can (·.w) (a+BitVec.ofNat 64 j)) :
    ∃ τ out es, SailX86.Goes T Observer.standard img base s.mem (Access s) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Outcome base s out := by
  have allowed e (h : Access s e) : SailX86.Allowed T e := by
    intro j hj
    rcases h with ⟨zero,_⟩ | ⟨size,addr⟩
    · omega
    · cases st : e.isStore
      · rw [st] at addr
        exact reads e.addr addr j (by omega)
      · rw [st] at addr
        exact writes e.addr addr j (by omega)
  have runs u : ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      (Outcome base s out ∧ ∀ e ∈ es, img.Runs base e) ∧
      ∀ e ∈ es, Access s e ∧ img.Runs base e := by
    obtain ⟨n,es,ran,mem,safe⟩ := ProcessorCopyLarge.result base s u lo hi loaded pc code
    exact ⟨n,output base s,es,ran,⟨⟨rfl,mem⟩,fun e he => (safe e he).2⟩,safe⟩
  obtain ⟨τ,out,es,goes,answer,_⟩ := SailX86.carry SailX86.walks
    (by decide : .accessMask ∈ Observer.standard) relation pages allowed runs
    (fun _ _ q e he _ => features e.rip (q.2 e he))
  exact ⟨τ,out,es,goes,SailReturn.related goes,answer⟩

-- A bounded Sail setup; caller control flow and Linux mappings remain open.
theorem hosted (base : W) (s : State)
    (lo : 64 ≤ (s.reg 0).toNat) (hi : (s.reg 0).toNat ≤ 128)
    (loaded : img.In base s.mem) (pc : s.rip = base+361)
    (codeRoom : base.toNat + bs.length + 14 ≤ 2^21)
    (readRoom : ∀ a ∈ [s.reg 3,s.reg 3+32,tail s+s.reg 3,tail s+(s.reg 3+32)], a.toNat+32 ≤ 2^22)
    (writeRoom : ∀ a ∈ [s.reg 1,s.reg 1+32,tail s+s.reg 1,tail s+(s.reg 1+32)], 2^21 ≤ a.toNat ∧ a.toNat+32 ≤ 2^22)
    (flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (mxcsr : (s.reg Loc.mxcsr).toNat < 2^16) :
    ∃ T σ τ out es, SailX86.Rel T s σ ∧ SailX86.Pages T img base ∧
      SailX86.Goes T Observer.standard img base s.mem (Access s) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Outcome base s out := by
  obtain ⟨T,σ,relation,pages,features,allowed⟩ := SailX86.hosted (I := img) (base := base) codeRoom s flags mxcsr
  have reads a (ha : a ∈ [s.reg 3,s.reg 3+32,tail s+s.reg 3,tail s+(s.reg 3+32)]) j (hj : j < 32) : T.can (·.r) (a+BitVec.ofNat 64 j) := by
    have bound : (a+BitVec.ofNat 64 j).toNat+1 ≤ 2^22 := by
      have := readRoom a ha
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    have h := allowed ⟨0,a+BitVec.ofNat 64 j,1,false,[]⟩ (Or.inr ⟨bound,by simp⟩) 0 (by simp)
    simpa using h
  have writes a (ha : a ∈ [s.reg 1,s.reg 1+32,tail s+s.reg 1,tail s+(s.reg 1+32)]) j (hj : j < 32) : T.can (·.w) (a+BitVec.ofNat 64 j) := by
    have bound : (a+BitVec.ofNat 64 j).toNat+1 ≤ 2^22 ∧ 2^21 ≤ (a+BitVec.ofNat 64 j).toNat := by
      have := writeRoom a ha
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    have h := allowed ⟨0,a+BitVec.ofNat 64 j,1,true,[]⟩ (Or.inr ⟨bound.1,by simpa using bound.2⟩) 0 (by simp)
    simpa using h
  have code : Separate base s := by
    intro a ha i hi
    have := writeRoom a ha
    rw [BitVec.toNat_sub,BitVec.toNat_add base (BitVec.ofNat 64 i),BitVec.toNat_ofNat]
    change i < 518 at hi
    change base.toNat+518+14 ≤ 2^21 at codeRoom
    omega
  obtain ⟨τ,out,es,goes,related,answer⟩ := result base s T σ lo hi loaded pc code
    relation pages (fun a _ => features a) reads writes
  exact ⟨T,σ,τ,out,es,relation,pages,goes,related,answer⟩

#print axioms result
#print axioms hosted
end SailCopyLarge
