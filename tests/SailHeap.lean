-- SPDX-License-Identifier: Apache-2.0
import SailReturn
import ProcessorHeap

noncomputable section
namespace SailHeap
open Isa Isa.Core ProcessorHeap
abbrev img : Image := ProcessorRun.image bs
def Footprint (base : W) (s : State) (e : Event) : Prop := Access base s e ∧ img.Runs base e

theorem result (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St)
    (loaded : img.In base s.mem) (pc : s.rip = base)
    (room : Room base s) (ret : ReturnSeparate base s) (code : CodeSeparate base s)
    (relation : SailX86.Rel T s σ) (pages : SailX86.Pages T img base)
    (features : ∀ a, (a-base).toNat < bs.length → SailX86.Has σ s.mem a)
    (reads : ∀ a ∈ [tlsAddress base s,binAddress base s,page base s+16,block base s,page base s+24,s.reg 4],
      ∀ j < 8, T.can (·.r) (a+BitVec.ofNat 64 j))
    (writes : ∀ a ∈ [page base s+16,page base s+24], ∀ j < 8, T.can (·.w) (a+BitVec.ofNat 64 j)) :
    ∃ τ es, SailX86.Goes T Observer.standard img base s.mem (Footprint base s) s σ es (output base s) τ ∧
      SailX86.Rel T (output base s) τ := by
  have allowed e (h : Footprint base s e) : SailX86.Allowed T e := by
    intro j hj
    rcases h.1 with ⟨zero,_⟩ | ⟨size,addr⟩
    · omega
    · cases st : e.isStore
      · rw [st] at addr
        exact reads e.addr addr j (by omega)
      · rw [st] at addr
        exact writes e.addr addr j (by omega)
  have steps u : ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      (out = output base s ∧ ∀ e ∈ es, img.Runs base e) ∧
      ∀ e ∈ es, Footprint base s e ∧ img.Runs base e := by
    obtain ⟨n,es,ran,safe⟩ := ProcessorHeap.result base s u loaded pc room ret code
    exact ⟨n,output base s,es,ran,⟨rfl,fun e he => (safe e he).2⟩,fun e he => ⟨safe e he,(safe e he).2⟩⟩
  obtain ⟨τ,out,es,goes,⟨rfl,_⟩,_⟩ :=
    SailX86.carry SailX86.walks (by decide : .accessMask ∈ Observer.standard)
      relation pages allowed steps (fun _ _ q e he _ => features e.rip (q.2 e he))
  exact ⟨τ,es,goes,SailReturn.related goes⟩

-- A bounded Sail model witness, not a Linux loader or heap-initialization proof.
theorem hosted (base : W) (s : State)
    (loaded : img.In base s.mem) (pc : s.rip = base) (room : Room base s) (ret : ReturnSeparate base s)
    (codeRoom : base.toNat + bs.length + 14 ≤ 2^21)
    (readRoom : ∀ a ∈ [tlsAddress base s,binAddress base s,page base s+16,block base s,page base s+24,s.reg 4],
      a.toNat+8 ≤ 2^22)
    (writeRoom : ∀ a ∈ [page base s+16,page base s+24], 2^21 ≤ a.toNat ∧ a.toNat+8 ≤ 2^22)
    (flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (mxcsr : (s.reg Loc.mxcsr).toNat < 2^16) :
    ∃ T σ τ es, SailX86.Rel T s σ ∧ SailX86.Pages T img base ∧
      SailX86.Goes T Observer.standard img base s.mem (Footprint base s) s σ es (output base s) τ ∧
      SailX86.Rel T (output base s) τ := by
  obtain ⟨T,σ,relation,pages,features,allowed⟩ := SailX86.hosted (I := img) (base := base) codeRoom s flags mxcsr
  have reads a (ha : a ∈ [tlsAddress base s,binAddress base s,page base s+16,block base s,page base s+24,s.reg 4])
      j (hj : j < 8) : T.can (·.r) (a+BitVec.ofNat 64 j) := by
    have bound : (a+BitVec.ofNat 64 j).toNat+1 ≤ 2^22 := by
      have := readRoom a ha
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    have h := allowed ⟨0,a+BitVec.ofNat 64 j,1,false,[]⟩ (Or.inr ⟨bound,by simp⟩) 0 (by simp)
    simpa using h
  have writes a (ha : a ∈ [page base s+16,page base s+24]) j (hj : j < 8) :
      T.can (·.w) (a+BitVec.ofNat 64 j) := by
    have bound : (a+BitVec.ofNat 64 j).toNat+1 ≤ 2^22 ∧ 2^21 ≤ (a+BitVec.ofNat 64 j).toNat := by
      have := writeRoom a ha
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    have h := allowed ⟨0,a+BitVec.ofNat 64 j,1,true,[]⟩ (Or.inr ⟨bound.1,by simpa using bound.2⟩) 0 (by simp)
    simpa using h
  have code : CodeSeparate base s := by
    intro a ha k hk
    have := writeRoom a ha
    rw [BitVec.toNat_sub,BitVec.toNat_add base (BitVec.ofNat 64 k),BitVec.toNat_ofNat]
    omega
  obtain ⟨τ,es,goes,related⟩ := result base s T σ loaded pc room ret code relation pages
    (fun a _ => features a) reads writes
  exact ⟨T,σ,τ,es,relation,pages,goes,related⟩

#print axioms result
#print axioms hosted
end SailHeap
