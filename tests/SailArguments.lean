-- SPDX-License-Identifier: Apache-2.0
import SailReturn
import ProcessorArguments

noncomputable section
namespace SailArguments
open Isa Isa.Core ProcessorArguments

abbrev img : Image := ProcessorRun.image bs
abbrev Footprint (s : State) (ts : List Byte) (xs : List W) := ReadEvent (Reads s ts.length xs.length)
def Outcome (s : State) (ts : List Byte) (xs : List W) (out : State) : Prop :=
  Returned s (BitVec.ofNat 64 (RuntimeArguments.accepts (ts.map BitVec.toNat) (xs.map BitVec.toNat)).toNat) out

theorem result (base : W) (s : State) (ts : List Byte) (xs : List W)
    (T : SailX86.Setup) (σ : SailX86.St)
    (loaded : img.In base s.mem) (pc : s.rip = base)
    (params : bytesAt s.mem (s.reg 7) ts) (args : wordsAt s.mem (s.reg 2) xs)
    (paramsLen : s.reg 6 = BitVec.ofNat 64 ts.length) (argsLen : s.reg 1 = BitVec.ofNat 64 xs.length)
    (paramBound : ts.length < 2^64) (argBound : xs.length < 2^64)
    (relation : SailX86.Rel T s σ) (pages : SailX86.Pages T img base)
    (features : ∀ a, (a-base).toNat < bs.length → SailX86.Has σ s.mem a)
    (stack : ∀ j < 8, T.can (·.r) (s.reg 4 + BitVec.ofNat 64 j))
    (parameterPages : ∀ j < ts.length, T.can (·.r) (s.reg 7 + BitVec.ofNat 64 j))
    (argumentPages : ∀ j < 8*xs.length, T.can (·.r) (s.reg 2 + BitVec.ofNat 64 j)) :
    ∃ τ out es, SailX86.Goes T Observer.standard img base s.mem (Footprint s ts xs) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Outcome s ts xs out := by
  have allowed e (h : Footprint s ts xs e) : SailX86.Allowed T e := by
    intro j hj
    rw [h.1]
    rcases h.2 with zero | read
    · omega
    rcases read with ⟨addr,size⟩ | ⟨k,hk,addr,size⟩ | ⟨k,hk,addr,size⟩
    · rw [addr]
      exact stack j (by omega)
    · have zero : j = 0 := by omega
      rw [addr,zero]
      simpa using parameterPages k hk
    · have h := argumentPages (8*k+j) (by omega)
      rw [addr]
      simpa [BitVec.ofNat_add,← BitVec.add_assoc] using h
  have runs u : ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      (Outcome s ts xs out ∧ ∀ e ∈ es, img.Runs base e) ∧
      ∀ e ∈ es, Footprint s ts xs e ∧ img.Runs base e := by
    obtain ⟨n,out,es,ran,answer,safe⟩ := ProcessorArguments.traced base s ts xs loaded pc params args
      paramsLen argsLen paramBound argBound u
    exact ⟨n,out,es,ran,⟨answer,fun e he => (safe e he).2⟩,safe⟩
  obtain ⟨τ,out,es,goes,answer,_⟩ :=
    SailX86.carry SailX86.walks (by decide : .accessMask ∈ Observer.standard)
      relation pages allowed runs (fun _ _ q e he _ => features e.rip (q.2 e he))
  exact ⟨τ,out,es,goes,SailReturn.related goes,answer⟩

-- A bounded Sail model witness, retaining all original argument semantics.
-- Linux loading and establishing these permissions for a real caller remain open.
theorem hosted (base : W) (s : State) (ts : List Byte) (xs : List W)
    (loaded : img.In base s.mem) (pc : s.rip = base)
    (params : bytesAt s.mem (s.reg 7) ts) (args : wordsAt s.mem (s.reg 2) xs)
    (paramsLen : s.reg 6 = BitVec.ofNat 64 ts.length) (argsLen : s.reg 1 = BitVec.ofNat 64 xs.length)
    (codeRoom : base.toNat + bs.length + 14 ≤ 2^21)
    (stackRoom : (s.reg 4).toNat + 8 ≤ 2^22)
    (parameterRoom : (s.reg 7).toNat + ts.length ≤ 2^22)
    (argumentRoom : (s.reg 2).toNat + 8*xs.length ≤ 2^22)
    (flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (mxcsr : (s.reg Loc.mxcsr).toNat < 2^16) :
    ∃ T σ τ out es, SailX86.Rel T s σ ∧ SailX86.Pages T img base ∧
      SailX86.Goes T Observer.standard img base s.mem (Footprint s ts xs) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Outcome s ts xs out := by
  obtain ⟨T,σ,relation,pages,features,allowed⟩ := SailX86.hosted (I := img) (base := base) codeRoom s flags mxcsr
  have readable (a : W) (bound : a.toNat+1 ≤ 2^22) : T.can (·.r) a := by
    have h := allowed ⟨0,a,1,false,[]⟩ (Or.inr ⟨bound,by simp⟩) 0 (by simp)
    simpa using h
  have stack j (hj : j < 8) : T.can (·.r) (s.reg 4 + BitVec.ofNat 64 j) := by
    apply readable
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have parameters j (hj : j < ts.length) : T.can (·.r) (s.reg 7 + BitVec.ofNat 64 j) := by
    apply readable
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have arguments j (hj : j < 8*xs.length) : T.can (·.r) (s.reg 2 + BitVec.ofNat 64 j) := by
    apply readable
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  obtain ⟨τ,out,es,goes,related,answer⟩ := result base s ts xs T σ loaded pc params args
    paramsLen argsLen (by omega) (by omega) relation pages (fun a _ => features a) stack parameters arguments
  exact ⟨T,σ,τ,out,es,relation,pages,goes,related,answer⟩

#print axioms result
#print axioms hosted
end SailArguments
