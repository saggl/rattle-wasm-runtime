-- SPDX-License-Identifier: Apache-2.0
import ProcessorCloneWide
import ProcessorCloneZero
open Isa Isa.Core
namespace ProcessorCloneCapacity
open ProcessorCloneWithin (prepared length CodeSeparate StackSeparate SourceSeparate Outcome Footprint Trace)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write

def output (base : W) (s : State) (v : W) : State :=
  if s.reg 2 = 0 then ProcessorCloneZero.exactOutput base s
  else if (s.reg 2).toNat ≤ 16 then
    ProcessorCopyReturn.output (ProcessorCopyBody.copied base (prepared base s v))
  else ProcessorCopyReturn.output (ProcessorCopyWideBody.copied base (prepared base s v))

private theorem empty_outcome (base : W) (s : State) (zero : s.reg 2 = 0) :
    Outcome base s (ProcessorCloneZero.exactOutput base s) := by
  have restore := ProcessorCloneZero.restores base s zero
  rw [ProcessorCloneZero.exact_state] at restore
  obtain ⟨sp,ret,r0,r2,r1,r5,r3,mem⟩ := restore
  refine ⟨sp,ret,r0,r2,?_,r5,r3,?_⟩
  · rw [zero]
    exact r1.trans (by bv_omega)
  · intro a
    rw [mem]
    simp [length,zero]

private theorem empty_trace (base : W) (s : State) (e : Event)
    (h : ProcessorCloneZero.Trace base s e) : Trace base s e := by
  rcases h with entry | slots | resume | ⟨ret,pos⟩
  · exact Or.inl entry
  · exact Or.inr (Or.inl slots)
  · exact Or.inr (Or.inr (Or.inl resume))
  · exact Or.inr (Or.inr (Or.inr ⟨Or.inr ret,pos⟩))

theorem result (base : W) (s : State) (u : Nat → Loc → W)
    (loaded : (ProcessorRun.image ProcessorCopy.bs).In base s.mem) (pc : s.rip = base)
    (stack : ProcessorCloneEnter.StackRoom s) (descriptor : ProcessorCloneEnter.DescriptorSeparate s)
    (code : ProcessorCloneEnter.Separate base s)
    (slots : (ProcessorRun.image ProcessorSlots.bs).In (base+992) s.mem)
    (slotsCode : ProcessorCloneReserve.Separate base s) (room : ProcessorCloneReserve.Room s)
    (fits : (s.reg 2).toNat < 2^61)
    (copyCode : CodeSeparate base s) (copyStack : StackSeparate s)
    (source : SourceSeparate s) (apart : 16 < (s.reg 2).toNat → ProcessorCloneWide.CopySeparate s) :
    ∃ n v out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      out = output base s v ∧ Outcome base s out ∧
      ∀ e ∈ es, Footprint s e ∧ Trace base s e := by
  by_cases zero : s.reg 2 = 0
  · obtain ⟨n,es,ran,safe⟩ := ProcessorCloneZero.result base s u loaded pc stack descriptor code slots slotsCode room.1 zero
    refine ⟨n,0,ProcessorCloneZero.exactOutput base s,es,ran,?_,empty_outcome base s zero,?_⟩
    · simp [output,zero]
    · intro e he
      have h := safe e he
      refine ⟨?_,empty_trace base s e h.2⟩
      exact h.1.elim Or.inl (fun x => Or.inr (Or.inl x))
  · have positive : 1 ≤ (s.reg 2).toNat := by
      have ne : (s.reg 2).toNat ≠ 0 := by
        intro eq
        apply zero
        exact BitVec.eq_of_toNat_eq eq
      omega
    by_cases small : (s.reg 2).toNat ≤ 16
    · obtain ⟨n,v,out,es,ran,exactState,answer,safe⟩ := ProcessorCloneWithin.result base s u loaded pc stack descriptor code slots slotsCode room
        positive small copyCode copyStack source
      exact ⟨n,v,out,es,ran,by simpa only [output,zero,small,↓reduceIte] using exactState.1,answer,safe⟩
    · have large : 16 < (s.reg 2).toNat := by omega
      obtain ⟨n,v,out,es,ran,exactState,answer,safe⟩ := ProcessorCloneWide.result base s u loaded pc stack descriptor code slots slotsCode room
        large fits copyCode copyStack source (apart large)
      exact ⟨n,v,out,es,ran,by simpa only [output,zero,small,↓reduceIte] using exactState.1,answer,safe⟩

#print axioms result
end ProcessorCloneCapacity
