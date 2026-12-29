-- SPDX-License-Identifier: Apache-2.0
import SailReturn
import ProcessorGlobal

noncomputable section
namespace SailGlobal
open Isa Isa.Core ProcessorGlobal

abbrev img : Image := ProcessorRun.image bs
def Outcome (base : W) (s : State) (rs : List (W × Nat × Bool)) (vs : List W) (out : State) : Prop :=
  (out.rip, (out.reg 13).toNat) =
    (match RuntimeGlobal.read_global (rs.map fun g => (g.1.toNat,g.2))
      (vs.map BitVec.toNat) (s.reg 5).toNat with
    | none => (base+71, (s.reg 13).toNat)
    | some x => (base+233, x)) ∧ out.mem = s.mem ∧
  ∀ l, l ∉ [0,1,2,5,6,7,11,13,16,17,18,19] → out.reg l = s.reg l

-- The global-read block selects its success or failure continuation.
-- Neither continuation is executed by this theorem.
theorem result (base : W) (s : State) (rs : List (W × Nat × Bool)) (vs : List W)
    (T : SailX86.Setup) (σ : SailX86.St)
    (loaded : img.In base s.mem) (pc : s.rip = base) (data : Layout s rs vs)
    (relation : SailX86.Rel T s σ) (pages : SailX86.Pages T img base)
    (features : ∀ a, (a-base).toNat < bs.length → SailX86.Has σ s.mem a)
    (reads : ∀ a ∈ addresses s, ∀ j < 8, T.can (·.r) (a + BitVec.ofNat 64 j)) :
    ∃ τ out es, SailX86.Goes T Observer.standard img base s.mem (Footprint s) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Outcome base s rs vs out := by
  have allowed e (h : Footprint s e) : SailX86.Allowed T e := by
    intro j hj
    rw [h.1]
    rcases h.2 with zero | ⟨size,addr⟩
    · omega
    · exact reads e.addr addr j (by omega)
  have runs u : ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      (Outcome base s rs vs out ∧ ∀ e ∈ es, img.Runs base e) ∧
      ∀ e ∈ es, Footprint s e ∧ img.Runs base e := by
    obtain ⟨n,out,es,ran,value,mem,frame,safe⟩ := traced_reads base s rs vs u loaded pc data
    exact ⟨n,out,es,ran,⟨⟨value,mem,frame⟩,fun e he => (safe e he).2⟩,safe⟩
  obtain ⟨τ,out,es,goes,answer,_⟩ :=
    SailX86.carry SailX86.walks (by decide : .accessMask ∈ Observer.standard)
      relation pages allowed runs (fun _ _ q e he _ => features e.rip (q.2 e he))
  exact ⟨τ,out,es,goes,SailReturn.related goes,answer⟩

-- A concrete bounded model setup. Establishing these premises for the Linux
-- caller, including its global-reference and value representations, remains a separate proof.
theorem hosted (base : W) (s : State) (rs : List (W × Nat × Bool)) (vs : List W)
    (loaded : img.In base s.mem) (pc : s.rip = base) (data : Layout s rs vs)
    (codeRoom : base.toNat + bs.length + 14 ≤ 2^21)
    (readRoom : ∀ a ∈ addresses s, a.toNat+8 ≤ 2^22)
    (flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (mxcsr : (s.reg Loc.mxcsr).toNat < 2^16) :
    ∃ T σ τ out es, SailX86.Rel T s σ ∧ SailX86.Pages T img base ∧
      SailX86.Goes T Observer.standard img base s.mem (Footprint s) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Outcome base s rs vs out := by
  obtain ⟨T,σ,relation,pages,features,allowed⟩ := SailX86.hosted (I := img) (base := base) codeRoom s flags mxcsr
  have reads a (ha : a ∈ addresses s) j (hj : j < 8) : T.can (·.r) (a+BitVec.ofNat 64 j) := by
    have bound : (a+BitVec.ofNat 64 j).toNat+1 ≤ 2^22 := by
      have := readRoom a ha
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    have h := allowed ⟨0,a+BitVec.ofNat 64 j,1,false,[]⟩ (Or.inr ⟨bound,by simp⟩) 0 (by simp)
    simpa using h
  obtain ⟨τ,out,es,goes,related,answer⟩ := result base s rs vs T σ loaded pc data
    relation pages (fun a _ => features a) reads
  exact ⟨T,σ,τ,out,es,relation,pages,goes,related,answer⟩

#print axioms result
#print axioms hosted
end SailGlobal
