-- SPDX-License-Identifier: Apache-2.0
import SailReturn
import ProcessorRelocate

noncomputable section
namespace SailRelocate
open Isa Isa.Core ProcessorRelocate

abbrev img : Image := ProcessorRun.image bs

def Outcome (s : State) (base lo hi : Nat) (rows : List (Nat × Nat)) (out : State) : Prop :=
  out.mem = ProcessorMemory.memory (Relocate.applyRows base (ProcessorMemory.view s.mem) rows) ∧
  (∀ a : W, a.toNat < base+lo ∨ base+hi ≤ a.toNat → out.mem a = s.mem a) ∧
  Frame s out ∧ out.reg 3 = BitVec.ofNat 64 base ∧
  out.reg 6 = BitVec.ofNat 64 (base+stop) ∧ out.reg 7 = BitVec.ofNat 64 (base+stop) ∧
  out.rip = codeBase (BitVec.ofNat 64 base) + 55

theorem result (s : State) (base lo hi : Nat) (rows : List (Nat × Nat))
    (T : SailX86.Setup) (σ : SailX86.St)
    (loaded : img.In (codeBase (BitVec.ofNat 64 base)) s.mem)
    (pc : s.rip = codeBase (BitVec.ofNat 64 base))
    (valid : Relocate.table (ProcessorMemory.view s.mem) lo hi (base+first) rows)
    (count : first + 24 * rows.length = stop)
    (separate : entry + bs.length ≤ lo) (ordered : lo ≤ hi) (fits : base+hi ≤ 2^64)
    (relation : SailX86.Rel T s σ)
    (pages : SailX86.Pages T img (codeBase (BitVec.ofNat 64 base)))
    (features : ∀ a, (a-codeBase (BitVec.ofNat 64 base)).toNat < bs.length → SailX86.Has σ s.mem a)
    (table : ∀ a, base+first ≤ a.toNat → a.toNat < base+stop → T.can (·.r) a)
    (writable : ∀ a, base+lo ≤ a.toNat → a.toNat < base+hi → T.can (·.w) a) :
    ∃ τ out es, SailX86.Goes T Observer.standard img (codeBase (BitVec.ofNat 64 base)) s.mem
      (Accesses (BitVec.ofNat 64 base) (base+lo) (base+hi)) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Outcome s base lo hi rows out := by
  have tableBefore : stop < lo := Nat.lt_of_lt_of_le (by decide : stop < entry + bs.length) separate
  have baseWord : (BitVec.ofNat 64 base).toNat = base := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have allowed e (h : Accesses (BitVec.ofNat 64 base) (base+lo) (base+hi) e) : SailX86.Allowed T e := by
    intro j hj
    cases st : e.isStore
    · have r := h.2 st
      rcases r with zero | ⟨lo,hi⟩
      · omega
      rw [baseWord] at lo hi
      apply table
      all_goals rw [BitVec.toNat_add,BitVec.toNat_ofNat]; have := e.addr.isLt; omega
    · have r := h.1 st
      apply writable
      all_goals rw [BitVec.toNat_add,BitVec.toNat_ofNat]; have := e.addr.isLt; omega
  have runs u : ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      (Outcome s base lo hi rows out ∧ ∀ e ∈ es, img.Runs (codeBase (BitVec.ofNat 64 base)) e) ∧
      ∀ e ∈ es, Accesses (BitVec.ofNat 64 base) (base+lo) (base+hi) e ∧
        img.Runs (codeBase (BitVec.ofNat 64 base)) e := by
    obtain ⟨n,out,es,ran,mem,same,frame,bias,ptr,limit,exit,safe⟩ :=
      ProcessorRelocate.traced s base lo hi rows loaded pc valid count separate ordered fits u
    exact ⟨n,out,es,ran,⟨⟨mem,same,frame,bias,ptr,limit,exit⟩,fun e he => (safe e he).2⟩,safe⟩
  obtain ⟨τ,out,es,goes,answer,_⟩ :=
    SailX86.carry SailX86.walks (by decide : .accessMask ∈ Observer.standard)
      relation pages allowed runs (fun _ _ q e he _ => features e.rip (q.2 e he))
  exact ⟨τ,out,es,goes,SailReturn.related goes,answer⟩

-- A model witness with executable code below 2 MiB and writable data in 2–4 MiB.
-- This does not establish Linux loading or physical-machine behavior.
theorem hosted (s : State) (base lo hi : Nat) (rows : List (Nat × Nat))
    (loaded : img.In (codeBase (BitVec.ofNat 64 base)) s.mem)
    (pc : s.rip = codeBase (BitVec.ofNat 64 base))
    (valid : Relocate.table (ProcessorMemory.view s.mem) lo hi (base+first) rows)
    (count : first + 24 * rows.length = stop)
    (separate : entry + bs.length ≤ lo) (ordered : lo ≤ hi)
    (codeRoom : base + entry + bs.length + 14 ≤ 2^21)
    (writableStart : 2^21 ≤ base+lo) (dataRoom : base+hi ≤ 2^22)
    (flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (mxcsr : (s.reg Loc.mxcsr).toNat < 2^16) :
    ∃ T σ τ out es, SailX86.Rel T s σ ∧
      SailX86.Pages T img (codeBase (BitVec.ofNat 64 base)) ∧
      SailX86.Goes T Observer.standard img (codeBase (BitVec.ofNat 64 base)) s.mem
        (Accesses (BitVec.ofNat 64 base) (base+lo) (base+hi)) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Outcome s base lo hi rows out := by
  have codeSmall : (codeBase (BitVec.ofNat 64 base)).toNat + img.bytes.length + 14 ≤ 2^21 := by
    change (BitVec.ofNat 64 base + BitVec.ofNat 64 entry).toNat + bs.length + 14 ≤ 2^21
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat]
    omega
  obtain ⟨T,σ,relation,pages,features,allowed⟩ := SailX86.hosted codeSmall s flags mxcsr
  have tableBefore : stop < lo := Nat.lt_of_lt_of_le (by decide : stop < entry + bs.length) separate
  have table (a : W) (_lo : base+first ≤ a.toNat) (hi : a.toNat < base+stop) : T.can (·.r) a := by
    have bound : a.toNat+1 ≤ 2^22 := by omega
    have h := allowed ⟨0,a,1,false,[]⟩ (Or.inr ⟨bound,by simp⟩) 0 (by simp)
    simpa using h
  have writable (a : W) (lo : base+lo ≤ a.toNat) (hi : a.toNat < base+hi) : T.can (·.w) a := by
    have bound : a.toNat+1 ≤ 2^22 := by omega
    have start : 2^21 ≤ a.toNat := by omega
    have h := allowed ⟨0,a,1,true,[]⟩ (Or.inr ⟨bound,by simpa using start⟩) 0 (by simp)
    simpa using h
  obtain ⟨τ,out,es,goes,related,answer⟩ := result s base lo hi rows T σ loaded pc valid count
    separate ordered (by omega) relation pages (fun a _ => features a) table writable
  exact ⟨T,σ,τ,out,es,relation,pages,goes,related,answer⟩

#print axioms result
#print axioms hosted
end SailRelocate
