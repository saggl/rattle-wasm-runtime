-- SPDX-License-Identifier: Apache-2.0
import ProcessorCloneWithin
import ProcessorCopyWideBody
open Isa Isa.Core
namespace ProcessorCloneWide
open ProcessorCloneWithin (reserved prepared prepared_values destination length CodeSeparate StackSeparate SourceSeparate Outcome Footprint Trace)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write

def CopySeparate (s : State) : Prop :=
  ∀ j < length s, length s ≤ (s.reg 6+BitVec.ofNat 64 j-destination s).toNat

private theorem access (s : State) (e : Event) (h : ProcessorCopyWideBody.Access s e) :
    ProcessorCopyBody.Access s e := by
  rcases h with copy | ret
  · apply Or.inl
    rcases copy with zero | ⟨size,span⟩
    · exact Or.inl zero
    · exact Or.inr ⟨by omega,by omega,by rwa [size]⟩
  · exact Or.inr ret

theorem result (base : W) (s : State) (u : Nat → Loc → W)
    (loaded : (ProcessorRun.image ProcessorCopy.bs).In base s.mem) (pc : s.rip = base)
    (stack : ProcessorCloneEnter.StackRoom s) (descriptor : ProcessorCloneEnter.DescriptorSeparate s)
    (code : ProcessorCloneEnter.Separate base s)
    (slots : (ProcessorRun.image ProcessorSlots.bs).In (base+992) s.mem)
    (slotsCode : ProcessorCloneReserve.Separate base s) (room : ProcessorCloneReserve.Room s)
    (large : 16 < (s.reg 2).toNat) (fits : (s.reg 2).toNat < 2^61)
    (copyCode : CodeSeparate base s) (copyStack : StackSeparate s)
    (source : SourceSeparate s) (apart : CopySeparate s) :
    ∃ n v out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      ProcessorCopyWideBody.Outcome base (prepared base s v) out ∧ Outcome base s out ∧
      ∀ e ∈ es, Footprint s e ∧ Trace base s e := by
  obtain ⟨n,xs,reserve,first⟩ := ProcessorCloneReserve.result base s u loaded pc stack descriptor code slots slotsCode room
  have values := ProcessorCloneWithin.selected_values base s
  have nonzero : ProcessorCloneResume.requested (reserved base s) ≠ 0 := by
    rw [values.2.1]
    intro zero
    rw [zero] at large
    exact (by decide : ¬ 16 < (0 : W).toNat) large
  obtain ⟨ys,resume,middle⟩ := ProcessorCloneResume.result base (reserved base s) (fun t => u (t+n))
    (ProcessorCloneReserve.loaded_image base s loaded code) rfl (values.1.trans values.2.1.symm) nonzero
  let v := u (7+n) 19
  have p := prepared_values base s v
  have count : ((prepared base s v).reg 0).toNat = length s := by
    rw [p.1,ProcessorCloneWithin.byte_count_bounded s fits]
  have afterImage : (ProcessorRun.image ProcessorCopy.bs).In base (prepared base s v).mem := by
    rw [p.2.2.2.2]
    exact ProcessorCloneReserve.loaded_image base s loaded code
  have separate := ProcessorCloneWithin.copy_separate_bounded base s v fits copyCode copyStack
  have apart' : ProcessorCopyWide.Separate (prepared base s v) := by
    unfold ProcessorCopyWide.Separate
    rw [count,p.2.1,p.2.2.1]
    exact apart
  obtain ⟨k,out,zs,copy,answer,last⟩ := ProcessorCopyWideBody.result base (prepared base s v) (fun t => u (t+(n+10)))
    (by rw [count]; unfold length; omega) apart' afterImage rfl separate.1 separate.2
  have trace e (he : e ∈ (xs++ys)++zs) : Trace base s e := by
    rcases List.mem_append.mp he with early | late
    · rcases List.mem_append.mp early with one | two
      · exact (first e one).elim Or.inl (fun h => Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl (middle e two)))
    · exact Or.inr (Or.inr (Or.inr ⟨access _ _ (last e late).1,(last e late).2⟩))
  exact ⟨n+10+k,v,out,(xs++ys)++zs,Isa.Link.runM_append (Isa.Link.runM_append reserve resume) copy,
    answer,ProcessorCloneWithin.copied_outcome base s out v fits source answer.2,
    fun e he => ⟨ProcessorCloneWithin.footprint_bounded base s e fits (trace e he),trace e he⟩⟩

#print axioms result
end ProcessorCloneWide
