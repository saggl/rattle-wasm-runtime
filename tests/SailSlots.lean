-- SPDX-License-Identifier: Apache-2.0
import SailReturn
import ProcessorSlots

noncomputable section
namespace SailSlots
open Isa Isa.Core ProcessorSlots
abbrev img : Image := ProcessorRun.image bs
def Footprint (base : W) (s : State) (e : Event) : Prop :=
  Access s e ∧ (e.rip-base).toNat < 24

-- The existing-capacity branch returns without executing the allocator or UD2.
theorem result (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St)
    (loaded : img.In base s.mem) (pc : s.rip = base)
    (room : Room s) (ret : ReturnSeparate s) (code : CodeSeparate base s)
    (relation : SailX86.Rel T s σ) (pages : SailX86.Pages T img base)
    (features : ∀ a, (a-base).toNat < 24 → SailX86.Has σ s.mem a)
    (reads : ∀ a ∈ [s.reg 7+16,s.reg 7+8,s.reg 4], ∀ j < 8, T.can (·.r) (a+BitVec.ofNat 64 j))
    (writes : ∀ j < 8, T.can (·.w) (s.reg 7+16+BitVec.ofNat 64 j)) :
    ∃ τ es, SailX86.Goes T Observer.standard img base s.mem (Footprint base s) s σ es (output s) τ ∧
      SailX86.Rel T (output s) τ := by
  have allowed e (h : Footprint base s e) : SailX86.Allowed T e := by
    intro j hj
    rcases h.1 with ⟨zero,_⟩ | ⟨size,addr⟩
    · omega
    · cases st : e.isStore
      · rw [st] at addr
        exact reads e.addr addr j (by omega)
      · rw [st] at addr
        rw [addr]
        exact writes j (by omega)
  have steps u : ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      (out = output s ∧ ∀ e ∈ es, (e.rip-base).toNat < 24) ∧
      ∀ e ∈ es, Footprint base s e ∧ img.Runs base e := by
    obtain ⟨n,es,ran,safe⟩ := ProcessorSlots.result base s u loaded pc room ret code
    refine ⟨n,output s,es,ran,⟨rfl,fun e he => (safe e he).2⟩,?_⟩
    intro e he
    exact ⟨safe e he,by have := (safe e he).2; change (e.rip-base).toNat < 177; omega⟩
  obtain ⟨τ,out,es,goes,⟨rfl,_⟩,_⟩ :=
    SailX86.carry SailX86.walks (by decide : .accessMask ∈ Observer.standard)
      relation pages allowed steps (fun _ _ q e he _ => features e.rip (q.2 e he))
  exact ⟨τ,es,goes,SailReturn.related goes⟩

-- Construct a model setup, keeping the return-slot separation explicit.
theorem hosted (base : W) (s : State)
    (loaded : img.In base s.mem) (pc : s.rip = base) (room : Room s) (ret : ReturnSeparate s)
    (codeRoom : base.toNat + bs.length + 14 ≤ 2^21)
    (readRoom : ∀ a ∈ [s.reg 7+16,s.reg 7+8,s.reg 4], a.toNat+8 ≤ 2^22)
    (writeRoom : 2^21 ≤ (s.reg 7+16).toNat ∧ (s.reg 7+16).toNat+8 ≤ 2^22)
    (flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (mxcsr : (s.reg Loc.mxcsr).toNat < 2^16) :
    ∃ T σ τ es, SailX86.Rel T s σ ∧ SailX86.Pages T img base ∧
      SailX86.Goes T Observer.standard img base s.mem (Footprint base s) s σ es (output s) τ ∧
      SailX86.Rel T (output s) τ := by
  obtain ⟨T,σ,relation,pages,features,allowed⟩ := SailX86.hosted (I := img) (base := base) codeRoom s flags mxcsr
  have reads a (ha : a ∈ [s.reg 7+16,s.reg 7+8,s.reg 4]) j (hj : j < 8) :
      T.can (·.r) (a+BitVec.ofNat 64 j) := by
    have bound : (a+BitVec.ofNat 64 j).toNat+1 ≤ 2^22 := by
      have := readRoom a ha
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    have h := allowed ⟨0,a+BitVec.ofNat 64 j,1,false,[]⟩ (Or.inr ⟨bound,by simp⟩) 0 (by simp)
    simpa using h
  have writes j (hj : j < 8) : T.can (·.w) (s.reg 7+16+BitVec.ofNat 64 j) := by
    have bound : (s.reg 7+16+BitVec.ofNat 64 j).toNat+1 ≤ 2^22 ∧
        2^21 ≤ (s.reg 7+16+BitVec.ofNat 64 j).toNat := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    have h := allowed ⟨0,s.reg 7+16+BitVec.ofNat 64 j,1,true,[]⟩ (Or.inr ⟨bound.1,by simpa using bound.2⟩) 0 (by simp)
    simpa using h
  have separate : CodeSeparate base s := by
    intro k hk
    rw [BitVec.toNat_sub,BitVec.toNat_add base (BitVec.ofNat 64 k),BitVec.toNat_ofNat]
    omega
  obtain ⟨τ,es,goes,related⟩ := result base s T σ loaded pc room ret separate relation pages
    (fun a _ => features a) reads writes
  exact ⟨T,σ,τ,es,relation,pages,goes,related⟩

#print axioms result
#print axioms hosted
def ResumeFootprint (base : W) (s : State) (e : Event) : Prop :=
  ResumeAccess s e ∧ ResumePC base e

theorem resumes (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St)
    (loaded : img.In base s.mem) (pc : s.rip = base+126)
    (separate : ResumeSeparate s) (code : ResumeCodeSeparate base s)
    (relation : SailX86.Rel T s σ) (pages : SailX86.Pages T img base)
    (features : ∀ a, (a-base).toNat ∈ [126,131,136,139,144,148,153,156,19,23] → SailX86.Has σ s.mem a)
    (reads : ∀ a ∈ [s.reg 4+32,s.reg 4+16,s.reg 4+24,descriptor s+16,s.reg 4+40],
      ∀ j < 8, T.can (·.r) (a+BitVec.ofNat 64 j))
    (writes : ∀ a ∈ [descriptor s,descriptor s+8,descriptor s+16],
      ∀ j < 8, T.can (·.w) (a+BitVec.ofNat 64 j)) :
    ∃ τ es, SailX86.Goes T Observer.standard img base s.mem (ResumeFootprint base s)
      s σ es (resumeOutput s) τ ∧ SailX86.Rel T (resumeOutput s) τ := by
  have allowed e (h : ResumeFootprint base s e) : SailX86.Allowed T e := by
    intro j hj
    rcases h.1 with ⟨zero,_⟩ | ⟨size,addr⟩
    · omega
    · cases st : e.isStore
      · rw [st] at addr
        exact reads e.addr addr j (by omega)
      · rw [st] at addr
        exact writes e.addr addr j (by omega)
  have steps u : ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      (out = resumeOutput s ∧ ∀ e ∈ es, ResumePC base e) ∧
      ∀ e ∈ es, ResumeFootprint base s e ∧ img.Runs base e := by
    obtain ⟨n,es,ran,safe⟩ := ProcessorSlots.resumes base s u loaded pc separate code
    refine ⟨n,resumeOutput s,es,ran,⟨rfl,fun e he => (safe e he).2⟩,?_⟩
    intro e he
    refine ⟨safe e he,?_⟩
    have h := (safe e he).2
    simp only [ResumePC,List.mem_cons,List.mem_nil_iff,or_false] at h
    change (e.rip-base).toNat < 177
    omega
  obtain ⟨τ,out,es,goes,⟨rfl,_⟩,_⟩ :=
    SailX86.carry SailX86.walks (by decide : .accessMask ∈ Observer.standard)
      relation pages allowed steps (fun _ _ q e he _ => features e.rip (q.2 e he))
  exact ⟨τ,es,goes,SailReturn.related goes⟩

theorem resumes_hosted (base : W) (s : State)
    (loaded : img.In base s.mem) (pc : s.rip = base+126) (separate : ResumeSeparate s)
    (codeRoom : base.toNat + bs.length + 14 ≤ 2^21)
    (readRoom : ∀ a ∈ [s.reg 4+32,s.reg 4+16,s.reg 4+24,descriptor s+16,s.reg 4+40], a.toNat+8 ≤ 2^22)
    (writeRoom : ∀ a ∈ [descriptor s,descriptor s+8,descriptor s+16], 2^21 ≤ a.toNat ∧ a.toNat+8 ≤ 2^22)
    (flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (mxcsr : (s.reg Loc.mxcsr).toNat < 2^16) :
    ∃ T σ τ es, SailX86.Rel T s σ ∧ SailX86.Pages T img base ∧
      SailX86.Goes T Observer.standard img base s.mem (ResumeFootprint base s) s σ es (resumeOutput s) τ ∧
      SailX86.Rel T (resumeOutput s) τ := by
  obtain ⟨T,σ,relation,pages,features,allowed⟩ := SailX86.hosted (I := img) (base := base) codeRoom s flags mxcsr
  have reads a (ha : a ∈ [s.reg 4+32,s.reg 4+16,s.reg 4+24,descriptor s+16,s.reg 4+40]) j (hj : j < 8) :
      T.can (·.r) (a+BitVec.ofNat 64 j) := by
    have bound : (a+BitVec.ofNat 64 j).toNat+1 ≤ 2^22 := by
      have := readRoom a ha
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    have h := allowed ⟨0,a+BitVec.ofNat 64 j,1,false,[]⟩ (Or.inr ⟨bound,by simp⟩) 0 (by simp)
    simpa using h
  have writes a (ha : a ∈ [descriptor s,descriptor s+8,descriptor s+16]) j (hj : j < 8) :
      T.can (·.w) (a+BitVec.ofNat 64 j) := by
    have bound : (a+BitVec.ofNat 64 j).toNat+1 ≤ 2^22 ∧ 2^21 ≤ (a+BitVec.ofNat 64 j).toNat := by
      have := writeRoom a ha
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    have h := allowed ⟨0,a+BitVec.ofNat 64 j,1,true,[]⟩ (Or.inr ⟨bound.1,by simpa using bound.2⟩) 0 (by simp)
    simpa using h
  have code : ResumeCodeSeparate base s := by
    intro a ha k hk
    have := writeRoom a ha
    rw [BitVec.toNat_sub,BitVec.toNat_add base (BitVec.ofNat 64 k),BitVec.toNat_ofNat]
    omega
  obtain ⟨τ,es,goes,related⟩ := resumes base s T σ loaded pc separate code relation pages
    (fun a _ => features a) reads writes
  exact ⟨T,σ,τ,es,relation,pages,goes,related⟩

#print axioms resumes
#print axioms resumes_hosted
def EntryFootprint (base : W) (s : State) (e : Event) : Prop :=
  EntryAccess s e ∧ (e.rip-base).toNat < 126

theorem enters (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St)
    (loaded : img.In base s.mem) (pc : s.rip = base)
    (empty : Empty s) (nonzero : s.reg 6 ≠ 0) (room : StackRoom s)
    (pointer : PointerSeparate s) (code : EntrySeparate base s)
    (relation : SailX86.Rel T s σ) (pages : SailX86.Pages T img base)
    (features : ∀ a, (a-base).toNat < 126 → SailX86.Has σ s.mem a)
    (reads : ∀ a ∈ [s.reg 7+16,s.reg 7+8,s.reg 7], ∀ j < 8, T.can (·.r) (a+BitVec.ofNat 64 j))
    (writes : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48],
      ∀ j < 8, T.can (·.w) (a+BitVec.ofNat 64 j)) :
    ∃ τ es, SailX86.Goes T Observer.standard img base s.mem (EntryFootprint base s)
      s σ es (entryOutput base s) τ ∧ SailX86.Rel T (entryOutput base s) τ := by
  have allowed e (h : EntryFootprint base s e) : SailX86.Allowed T e := by
    intro j hj
    rcases h.1 with ⟨zero,_⟩ | ⟨size,addr⟩
    · omega
    · cases st : e.isStore
      · rw [st] at addr
        exact reads e.addr addr j (by omega)
      · rw [st] at addr
        exact writes e.addr addr j (by omega)
  have steps u : ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      (out = entryOutput base s ∧ ∀ e ∈ es, (e.rip-base).toNat < 126) ∧
      ∀ e ∈ es, EntryFootprint base s e ∧ img.Runs base e := by
    obtain ⟨n,es,ran,safe⟩ := ProcessorSlots.enters base s u loaded pc empty nonzero room pointer code
    refine ⟨n,entryOutput base s,es,ran,⟨rfl,fun e he => (safe e he).2⟩,?_⟩
    intro e he
    exact ⟨safe e he,by have := (safe e he).2; change (e.rip-base).toNat < 177; omega⟩
  obtain ⟨τ,out,es,goes,⟨rfl,_⟩,_⟩ :=
    SailX86.carry SailX86.walks (by decide : .accessMask ∈ Observer.standard)
      relation pages allowed steps (fun _ _ q e he _ => features e.rip (q.2 e he))
  exact ⟨τ,es,goes,SailReturn.related goes⟩

theorem enters_hosted (base : W) (s : State)
    (loaded : img.In base s.mem) (pc : s.rip = base)
    (empty : Empty s) (nonzero : s.reg 6 ≠ 0) (room : StackRoom s) (pointer : PointerSeparate s)
    (codeRoom : base.toNat + bs.length + 14 ≤ 2^21)
    (readRoom : ∀ a ∈ [s.reg 7+16,s.reg 7+8,s.reg 7], a.toNat+8 ≤ 2^22)
    (writeRoom : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48], 2^21 ≤ a.toNat ∧ a.toNat+8 ≤ 2^22)
    (flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (mxcsr : (s.reg Loc.mxcsr).toNat < 2^16) :
    ∃ T σ τ es, SailX86.Rel T s σ ∧ SailX86.Pages T img base ∧
      SailX86.Goes T Observer.standard img base s.mem (EntryFootprint base s) s σ es (entryOutput base s) τ ∧
      SailX86.Rel T (entryOutput base s) τ := by
  obtain ⟨T,σ,relation,pages,features,allowed⟩ := SailX86.hosted (I := img) (base := base) codeRoom s flags mxcsr
  have reads a (ha : a ∈ [s.reg 7+16,s.reg 7+8,s.reg 7]) j (hj : j < 8) :
      T.can (·.r) (a+BitVec.ofNat 64 j) := by
    have bound : (a+BitVec.ofNat 64 j).toNat+1 ≤ 2^22 := by
      have := readRoom a ha
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    have h := allowed ⟨0,a+BitVec.ofNat 64 j,1,false,[]⟩ (Or.inr ⟨bound,by simp⟩) 0 (by simp)
    simpa using h
  have writes a (ha : a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48]) j (hj : j < 8) :
      T.can (·.w) (a+BitVec.ofNat 64 j) := by
    have bound : (a+BitVec.ofNat 64 j).toNat+1 ≤ 2^22 ∧ 2^21 ≤ (a+BitVec.ofNat 64 j).toNat := by
      have := writeRoom a ha
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    have h := allowed ⟨0,a+BitVec.ofNat 64 j,1,true,[]⟩ (Or.inr ⟨bound.1,by simpa using bound.2⟩) 0 (by simp)
    simpa using h
  have code : EntrySeparate base s := by
    intro a ha k hk
    have := writeRoom a ha
    rw [BitVec.toNat_sub,BitVec.toNat_add base (BitVec.ofNat 64 k),BitVec.toNat_ofNat]
    omega
  obtain ⟨τ,es,goes,related⟩ := enters base s T σ loaded pc empty nonzero room pointer code relation pages
    (fun a _ => features a) reads writes
  exact ⟨T,σ,τ,es,relation,pages,goes,related⟩

#print axioms enters
#print axioms enters_hosted
theorem enters_growth (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St)
    (loaded : img.In base s.mem) (pc : s.rip = base)
    (growth : GrowthRoom s) (room : StackRoom s)
    (pointer : PointerSeparate s) (code : EntrySeparate base s)
    (relation : SailX86.Rel T s σ) (pages : SailX86.Pages T img base)
    (features : ∀ a, (a-base).toNat < 126 → SailX86.Has σ s.mem a)
    (reads : ∀ a ∈ [s.reg 7+16,s.reg 7+8,s.reg 7], ∀ j < 8, T.can (·.r) (a+BitVec.ofNat 64 j))
    (writes : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48],
      ∀ j < 8, T.can (·.w) (a+BitVec.ofNat 64 j)) :
    ∃ τ es, SailX86.Goes T Observer.standard img base s.mem (EntryFootprint base s)
      s σ es (growthOutput base s) τ ∧ SailX86.Rel T (growthOutput base s) τ := by
  have allowed e (h : EntryFootprint base s e) : SailX86.Allowed T e := by
    intro j hj
    rcases h.1 with ⟨zero,_⟩ | ⟨size,addr⟩
    · omega
    · cases st : e.isStore
      · rw [st] at addr
        exact reads e.addr addr j (by omega)
      · rw [st] at addr
        exact writes e.addr addr j (by omega)
  have steps u : ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      (out = growthOutput base s ∧ ∀ e ∈ es, (e.rip-base).toNat < 126) ∧
      ∀ e ∈ es, EntryFootprint base s e ∧ img.Runs base e := by
    obtain ⟨n,es,ran,safe⟩ := ProcessorSlots.enters_growth base s u loaded pc growth room pointer code
    refine ⟨n,growthOutput base s,es,ran,⟨rfl,fun e he => (safe e he).2⟩,?_⟩
    intro e he
    exact ⟨safe e he,by have := (safe e he).2; change (e.rip-base).toNat < 177; omega⟩
  obtain ⟨τ,out,es,goes,⟨rfl,_⟩,_⟩ :=
    SailX86.carry SailX86.walks (by decide : .accessMask ∈ Observer.standard)
      relation pages allowed steps (fun _ _ q e he _ => features e.rip (q.2 e he))
  exact ⟨τ,es,goes,SailReturn.related goes⟩

theorem growth_hosted (base : W) (s : State)
    (loaded : img.In base s.mem) (pc : s.rip = base)
    (growth : GrowthRoom s) (room : StackRoom s) (pointer : PointerSeparate s)
    (codeRoom : base.toNat + bs.length + 14 ≤ 2^21)
    (readRoom : ∀ a ∈ [s.reg 7+16,s.reg 7+8,s.reg 7], a.toNat+8 ≤ 2^22)
    (writeRoom : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48], 2^21 ≤ a.toNat ∧ a.toNat+8 ≤ 2^22)
    (flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (mxcsr : (s.reg Loc.mxcsr).toNat < 2^16) :
    ∃ T σ τ es, SailX86.Rel T s σ ∧ SailX86.Pages T img base ∧
      SailX86.Goes T Observer.standard img base s.mem (EntryFootprint base s) s σ es (growthOutput base s) τ ∧
      SailX86.Rel T (growthOutput base s) τ := by
  obtain ⟨T,σ,relation,pages,features,allowed⟩ := SailX86.hosted (I := img) (base := base) codeRoom s flags mxcsr
  have reads a (ha : a ∈ [s.reg 7+16,s.reg 7+8,s.reg 7]) j (hj : j < 8) :
      T.can (·.r) (a+BitVec.ofNat 64 j) := by
    have bound : (a+BitVec.ofNat 64 j).toNat+1 ≤ 2^22 := by
      have := readRoom a ha
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    have h := allowed ⟨0,a+BitVec.ofNat 64 j,1,false,[]⟩ (Or.inr ⟨bound,by simp⟩) 0 (by simp)
    simpa using h
  have writes a (ha : a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48]) j (hj : j < 8) :
      T.can (·.w) (a+BitVec.ofNat 64 j) := by
    have bound : (a+BitVec.ofNat 64 j).toNat+1 ≤ 2^22 ∧ 2^21 ≤ (a+BitVec.ofNat 64 j).toNat := by
      have := writeRoom a ha
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    have h := allowed ⟨0,a+BitVec.ofNat 64 j,1,true,[]⟩ (Or.inr ⟨bound.1,by simpa using bound.2⟩) 0 (by simp)
    simpa using h
  have code : EntrySeparate base s := by
    intro a ha k hk
    have := writeRoom a ha
    rw [BitVec.toNat_sub,BitVec.toNat_add base (BitVec.ofNat 64 k),BitVec.toNat_ofNat]
    omega
  obtain ⟨τ,es,goes,related⟩ := enters_growth base s T σ loaded pc growth room pointer code relation pages
    (fun a _ => features a) reads writes
  exact ⟨T,σ,τ,es,relation,pages,goes,related⟩

#print axioms enters_growth
#print axioms growth_hosted

end SailSlots
