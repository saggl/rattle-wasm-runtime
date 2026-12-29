-- SPDX-License-Identifier: Apache-2.0
import SailReturn
import ProcessorLeb128
noncomputable section
namespace SailLeb128
open Isa Isa.Core ProcessorLeb128 ProcessorDecoder
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write

theorem result (base : W) (s : State) (xs : List Byte) (depth : Nat) (T : SailX86.Setup) (σ : SailX86.St)
    (loaded : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base)
    (length : (s.reg 6).toNat = xs.length)
    (bound : (s.reg 2).toNat ≤ 2^32) (bits : (s.reg 2).toNat ≤ 128^(depth+1)) (room : Room s depth) (sep : Separate s xs depth)
    (bytes : Bytes s.mem (s.reg 7) xs) (code : CodeSeparate base s depth)
    (relation : SailX86.Rel T s σ) (pages : SailX86.Pages T (ProcessorRun.image bs) base)
    (features : ∀ a, (a-base).toNat < bs.length → SailX86.Has σ s.mem a)
    (access : ∀ e, Allowed s xs depth e → SailX86.Allowed T e) :
    ∃ τ out es, SailX86.Goes T Observer.standard (ProcessorRun.image bs) base s.mem
        (Allowed s xs depth) s σ es out τ ∧ Result s out xs depth ∧ SailX86.Rel T out τ := by
  have runs u : ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      (Result s out xs depth ∧ ∀ e ∈ es, (ProcessorRun.image bs).Runs base e) ∧
      ∀ e ∈ es, Allowed s xs depth e ∧ (ProcessorRun.image bs).Runs base e := by
    obtain ⟨n,out,es,ran,answer,safe⟩ := ProcessorLeb128.result base s xs depth u loaded pc length bound bits room sep bytes code
    exact ⟨n,out,es,ran,⟨answer,fun e he => (safe e he).2⟩,safe⟩
  obtain ⟨τ,out,es,goes,answer,_⟩ := SailX86.carry SailX86.walks
    (by decide : .accessMask ∈ Observer.standard) relation pages access runs
    (fun _ _ q e he _ => features e.rip (q.2 e he))
  exact ⟨τ,out,es,goes,answer,SailReturn.related goes⟩

-- A bounded Sail witness. Establishing these conditions for Linux loading and a
-- physical caller is outside this theorem.
theorem hosted (base : W) (s : State) (xs : List Byte) (depth : Nat)
    (loaded : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base)
    (length : (s.reg 6).toNat = xs.length)
    (bound : (s.reg 2).toNat ≤ 2^32) (bits : (s.reg 2).toNat ≤ 128^(depth+1)) (sep : Separate s xs depth)
    (bytes : Bytes s.mem (s.reg 7) xs)
    (codeRoom : base.toNat+bs.length+14 ≤ 2^21)
    (stackRoom : 2^21 ≤ low s depth ∧ (s.reg 4).toNat+8 ≤ 2^22)
    (limit : (s.reg 15).toNat+32*(depth+1) ≤ (s.reg 4).toNat+8)
    (inputs : ∀ a ∈ pointers (s.reg 7) xs, a.toNat < 2^22)
    (flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (mxcsr : (s.reg Loc.mxcsr).toNat < 2^16) :
    ∃ T σ τ out es, SailX86.Rel T s σ ∧ SailX86.Pages T (ProcessorRun.image bs) base ∧
      SailX86.Goes T Observer.standard (ProcessorRun.image bs) base s.mem
        (Allowed s xs depth) s σ es out τ ∧ Result s out xs depth ∧ SailX86.Rel T out τ := by
  obtain ⟨T,σ,relation,pages,features,allowed⟩ := SailX86.hosted
    (I := ProcessorRun.image bs) (base := base) codeRoom s flags mxcsr
  have room : Room s depth := ⟨by have := stackRoom.2; omega,limit⟩
  have code : CodeSeparate base s depth := by
    intro i hi
    left
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    have lower := stackRoom.1
    omega
  have access e (h : Allowed s xs depth e) : SailX86.Allowed T e := by
    apply allowed e
    rcases h with quiet | byte | word
    · exact Or.inl quiet.2
    · right
      have bound := inputs e.addr byte.2.2
      refine ⟨?_,?_⟩
      · rw [byte.2.1]; omega
      · intro store; rw [byte.1] at store; cases store
    · right
      have lower := stackRoom.1
      have upper := stackRoom.2
      constructor
      · rw [word.1]
        have endBound := word.2.2
        cases st : e.isStore <;> simp only [st,Bool.false_eq_true,↓reduceIte,Nat.add_zero] at endBound <;> omega
      · intro _
        exact Nat.le_trans lower word.2.1
  obtain ⟨τ,out,es,goes,answer,related⟩ := result base s xs depth T σ loaded pc length bound bits room sep bytes code
    relation pages (fun a _ => features a) access
  exact ⟨T,σ,τ,out,es,relation,pages,goes,answer,related⟩

#print axioms result
#print axioms hosted
end SailLeb128
