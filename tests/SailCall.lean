-- SPDX-License-Identifier: Apache-2.0
import SailReturn
import ProcessorCall

noncomputable section
namespace SailCall
open Isa Isa.Core ProcessorCall
abbrev img : Image := ProcessorRun.image bs

-- Carry a fixed finite segment, retaining the exact final state and footprint.
private theorem transfer (base : W) (s final : State) (reads stores : List W)
    (T : SailX86.Setup) (σ : SailX86.St)
    (relation : SailX86.Rel T s σ) (pages : SailX86.Pages T img base)
    (features : ∀ a, (a-base).toNat < bs.length → SailX86.Has σ s.mem a)
    (readable : ∀ a ∈ reads, ∀ j < 8, T.can (·.r) (a+BitVec.ofNat 64 j))
    (writable : ∀ a ∈ stores, ∀ j < 8, T.can (·.w) (a+BitVec.ofNat 64 j))
    (runs : ∀ u, ∃ n es, runM X86.fetch Observer.standard n u s = some (final,es) ∧
      ∀ e ∈ es, ProcessorCall.Access reads stores e ∧ img.Runs base e) :
    ∃ τ es, SailX86.Goes T Observer.standard img base s.mem (ProcessorCall.Access reads stores) s σ es final τ ∧
      SailX86.Rel T final τ := by
  have allowed e (h : ProcessorCall.Access reads stores e) : SailX86.Allowed T e := by
    intro j hj
    rcases h with ⟨zero,_⟩ | ⟨size,addr⟩
    · omega
    · cases st : e.isStore
      · rw [st] at addr
        exact readable e.addr addr j (by omega)
      · rw [st] at addr
        exact writable e.addr addr j (by omega)
  have steps u : ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      (out = final ∧ ∀ e ∈ es, img.Runs base e) ∧
      ∀ e ∈ es, ProcessorCall.Access reads stores e ∧ img.Runs base e := by
    obtain ⟨n,es,ran,safe⟩ := runs u
    exact ⟨n,final,es,ran,⟨rfl,fun e he => (safe e he).2⟩,safe⟩
  obtain ⟨τ,out,es,goes,⟨rfl,_⟩,_⟩ :=
    SailX86.carry SailX86.walks (by decide : .accessMask ∈ Observer.standard)
      relation pages allowed steps (fun _ _ q e he _ => features e.rip (q.2 e he))
  exact ⟨τ,es,goes,SailReturn.related goes⟩

theorem enters (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St)
    (loaded : img.In base s.mem) (pc : s.rip = base) (sep : Separate base (entryStores s))
    (relation : SailX86.Rel T s σ) (pages : SailX86.Pages T img base)
    (features : ∀ a, (a-base).toNat < bs.length → SailX86.Has σ s.mem a)
    (readable : ∀ a ∈ entryReads s, ∀ j < 8, T.can (·.r) (a+BitVec.ofNat 64 j))
    (writable : ∀ a ∈ entryStores s, ∀ j < 8, T.can (·.w) (a+BitVec.ofNat 64 j)) :
    ∃ τ es, SailX86.Goes T Observer.standard img base s.mem
      (ProcessorCall.Access (entryReads s) (entryStores s)) s σ es (entryState base s) τ ∧
      SailX86.Rel T (entryState base s) τ :=
  transfer base s (entryState base s) _ _ T σ relation pages features readable writable
    (fun u => ProcessorCall.enters base s u loaded pc sep)

theorem resumes (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St)
    (loaded : img.In base s.mem) (pc : s.rip = base+74) (sep : Separate base (resumeStores s))
    (relation : SailX86.Rel T s σ) (pages : SailX86.Pages T img base)
    (features : ∀ a, (a-base).toNat < bs.length → SailX86.Has σ s.mem a)
    (writable : ∀ a ∈ resumeStores s, ∀ j < 8, T.can (·.w) (a+BitVec.ofNat 64 j)) :
    ∃ τ es, SailX86.Goes T Observer.standard img base s.mem
      (ProcessorCall.Access [] (resumeStores s)) s σ es (resumeState base s) τ ∧
      SailX86.Rel T (resumeState base s) τ :=
  transfer base s (resumeState base s) [] _ T σ relation pages features
    (fun _ h => False.elim (List.not_mem_nil h)) writable
    (fun u => ProcessorCall.resumes base s u loaded pc sep)

-- Common bounded model construction: executable code below 2 MiB and stack
-- words in the writable 2–4 MiB range. This is not a Linux process setup proof.
private theorem hosted (base : W) (s final : State) (reads stores : List W)
    (codeRoom : base.toNat + bs.length + 14 ≤ 2^21)
    (readRoom : ∀ a ∈ reads, a.toNat+8 ≤ 2^22)
    (writeRoom : ∀ a ∈ stores, 2^21 ≤ a.toNat ∧ a.toNat+8 ≤ 2^22)
    (flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (mxcsr : (s.reg Loc.mxcsr).toNat < 2^16)
    (runs : ∀ u, ∃ n es, runM X86.fetch Observer.standard n u s = some (final,es) ∧
      ∀ e ∈ es, ProcessorCall.Access reads stores e ∧ img.Runs base e) :
    ∃ T σ τ es, SailX86.Rel T s σ ∧ SailX86.Pages T img base ∧
      SailX86.Goes T Observer.standard img base s.mem (ProcessorCall.Access reads stores) s σ es final τ ∧
      SailX86.Rel T final τ := by
  obtain ⟨T,σ,relation,pages,features,allowed⟩ := SailX86.hosted (I := img) (base := base) codeRoom s flags mxcsr
  have readable a (ha : a ∈ reads) j (hj : j < 8) : T.can (·.r) (a+BitVec.ofNat 64 j) := by
    have bound : (a+BitVec.ofNat 64 j).toNat+1 ≤ 2^22 := by
      have := readRoom a ha
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    have h := allowed ⟨0,a+BitVec.ofNat 64 j,1,false,[]⟩ (Or.inr ⟨bound,by simp⟩) 0 (by simp)
    simpa using h
  have writable a (ha : a ∈ stores) j (hj : j < 8) : T.can (·.w) (a+BitVec.ofNat 64 j) := by
    have bound : (a+BitVec.ofNat 64 j).toNat+1 ≤ 2^22 ∧ 2^21 ≤ (a+BitVec.ofNat 64 j).toNat := by
      have := writeRoom a ha
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    have h := allowed ⟨0,a+BitVec.ofNat 64 j,1,true,[]⟩ (Or.inr ⟨bound.1,by simpa using bound.2⟩) 0 (by simp)
    simpa using h
  obtain ⟨τ,es,goes,related⟩ := transfer base s final reads stores T σ relation pages (fun a _ => features a) readable writable runs
  exact ⟨T,σ,τ,es,relation,pages,goes,related⟩

private theorem separated (base : W) (stores : List W)
    (codeRoom : base.toNat+bs.length+14 ≤ 2^21)
    (writeRoom : ∀ a ∈ stores, 2^21 ≤ a.toNat ∧ a.toNat+8 ≤ 2^22) : Separate base stores := by
  intro a ha k hk
  have := writeRoom a ha
  rw [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem enters_hosted (base : W) (s : State)
    (loaded : img.In base s.mem) (pc : s.rip = base)
    (codeRoom : base.toNat + bs.length + 14 ≤ 2^21)
    (readRoom : ∀ a ∈ entryReads s, a.toNat+8 ≤ 2^22)
    (writeRoom : ∀ a ∈ entryStores s, 2^21 ≤ a.toNat ∧ a.toNat+8 ≤ 2^22)
    (flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (mxcsr : (s.reg Loc.mxcsr).toNat < 2^16) :
    ∃ T σ τ es, SailX86.Rel T s σ ∧ SailX86.Pages T img base ∧
      SailX86.Goes T Observer.standard img base s.mem
        (ProcessorCall.Access (entryReads s) (entryStores s)) s σ es (entryState base s) τ ∧
      SailX86.Rel T (entryState base s) τ :=
  hosted base s (entryState base s) _ _ codeRoom readRoom writeRoom flags mxcsr
    (fun u => ProcessorCall.enters base s u loaded pc (separated base _ codeRoom writeRoom))

theorem resumes_hosted (base : W) (s : State)
    (loaded : img.In base s.mem) (pc : s.rip = base+74)
    (codeRoom : base.toNat + bs.length + 14 ≤ 2^21)
    (writeRoom : ∀ a ∈ resumeStores s, 2^21 ≤ a.toNat ∧ a.toNat+8 ≤ 2^22)
    (flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (mxcsr : (s.reg Loc.mxcsr).toNat < 2^16) :
    ∃ T σ τ es, SailX86.Rel T s σ ∧ SailX86.Pages T img base ∧
      SailX86.Goes T Observer.standard img base s.mem
        (ProcessorCall.Access [] (resumeStores s)) s σ es (resumeState base s) τ ∧
      SailX86.Rel T (resumeState base s) τ :=
  hosted base s (resumeState base s) [] _ codeRoom (fun _ h => False.elim (List.not_mem_nil h)) writeRoom flags mxcsr
    (fun u => ProcessorCall.resumes base s u loaded pc (separated base _ codeRoom writeRoom))

#print axioms enters
#print axioms resumes
#print axioms enters_hosted
#print axioms resumes_hosted
end SailCall
