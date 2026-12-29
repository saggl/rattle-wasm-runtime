-- SPDX-License-Identifier: Apache-2.0
import ProcessorCloneReserve
import ProcessorCloneResume
import ProcessorCopyReturn
open Isa Isa.Core
namespace ProcessorCloneZero
open ProcessorCloneEnter (field addresses)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write
abbrev reserved := ProcessorCloneReserve.output
abbrev returning (base : W) (s : State) := ProcessorCloneResume.zeroOutput base (reserved base s)
def output (base : W) (s : State) : State := ProcessorCopyReturn.output (returning base s)

def reads (s : State) : List W :=
  [s.reg 7,s.reg 7+8,s.reg 7+16,s.reg 4-160,s.reg 4-120,s.reg 4-112,s.reg 4-104,s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4]
def Access (s : State) (e : Event) : Prop :=
  (e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧ e.addr ∈ if e.isStore then addresses s else reads s)
def Trace (base : W) (s : State) (e : Event) : Prop :=
  (ProcessorCloneEnter.Access s e ∧ (ProcessorRun.image ProcessorCopy.bs).Runs base e) ∨
  (ProcessorSlots.Access (ProcessorCloneEnter.output base s) e ∧ (e.rip-(base+992)).toNat < 24) ∨
  (ProcessorCloneResume.Access (reserved base s) e ∧ (ProcessorRun.image ProcessorCopy.bs).Runs base e) ∨
  (ProcessorCopyReturn.Access (returning base s) e ∧ (ProcessorRun.image ProcessorCopy.bs).Runs base e)

private theorem returning_stack (base : W) (s : State) :
    (returning base s).reg 4 = s.reg 4-152 ∧
    (returning base s).mem = (reserved base s).mem := by
  simp [returning,ProcessorCloneResume.zeroOutput,setAll]
  rfl

def exactOutput (base : W) (s : State) : State :=
  {reg := fun l => if l = 4 then s.reg 4+8 else ProcessorCopyReturn.upper
      (setAll s.reg [(0,field s 0),(1,field s 16+s.reg 2),(2,field s 8),
        (6,s.reg 2),(7,s.reg 4-120),(8,field s 0),(16,0),(17,1),(18,0),(19,0)]) l
   mem := ProcessorCloneReserve.memory base s
   rip := s.mem.word (s.reg 4) 8 0}

theorem exact_state (base : W) (s : State) : output base s = exactOutput base s := by
  have saved := ProcessorCloneReserve.stack base s
  have frame := returning_stack base s
  have sp : (returning base s).reg 4 = (reserved base s).reg 4 := by rw [frame.1]; rfl
  simp only [output,ProcessorCopyReturn.output,sp,frame.2,saved.1,saved.2.1,saved.2.2.1,
    saved.2.2.2.2.1,saved.2.2.2.2.2.1,saved.2.2.2.2.2.2]
  have rsp : (reserved base s).reg 4+160 = s.reg 4+8 := by change s.reg 4-152+160=_; bv_omega
  rw [rsp]
  unfold exactOutput
  congr 1
  funext l
  by_cases sp : l = 4
  · simp [sp]
  · simp only [sp,↓reduceIte,ProcessorCopyReturn.upper]
    split
    · rfl
    · simp only [returning,ProcessorCloneResume.zeroOutput,reserved,ProcessorCloneReserve.output,
        ProcessorCloneReserve.entered,ProcessorCloneEnter.output,setAll]
      by_cases h : l ∈ [0,1,2,3,5,6,7,8,16,17,18,19]
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
        simp_all only [↓reduceIte]

-- All descriptor values and saved registers come from the original entry state.
theorem restores (base : W) (s : State) (zero : s.reg 2 = 0) :
    (output base s).reg 4 = s.reg 4+8 ∧ (output base s).rip = s.mem.word (s.reg 4) 8 0 ∧
    (output base s).reg 0 = field s 0 ∧ (output base s).reg 2 = field s 8 ∧
    (output base s).reg 1 = field s 16 ∧
    (output base s).reg 5 = s.reg 5 ∧ (output base s).reg 3 = s.reg 3 ∧
    (output base s).mem = ProcessorCloneReserve.memory base s := by
  have saved := ProcessorCloneReserve.stack base s
  have frame := returning_stack base s
  have sp : (returning base s).reg 4 = (reserved base s).reg 4 := by
    rw [frame.1]; rfl
  have h := ProcessorCopyReturn.restores (returning base s)
  rw [sp,frame.2,saved.1,saved.2.1,saved.2.2.1,saved.2.2.2.2.1,saved.2.2.2.2.2.1,saved.2.2.2.2.2.2] at h
  have stackEq : (reserved base s).reg 4+160 = s.reg 4+8 := by
    change s.reg 4-152+160 = s.reg 4+8
    bv_omega
  rw [stackEq,zero,show field s 16+(0 : W)=field s 16 by bv_omega] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,rfl⟩

private theorem execution (base : W) (s : State) (u : Nat → Loc → W)
    (loaded : (ProcessorRun.image ProcessorCopy.bs).In base s.mem) (pc : s.rip = base)
    (stack : ProcessorCloneEnter.StackRoom s) (descriptor : ProcessorCloneEnter.DescriptorSeparate s)
    (code : ProcessorCloneEnter.Separate base s)
    (slots : (ProcessorRun.image ProcessorSlots.bs).In (base+992) s.mem)
    (slotsCode : ProcessorCloneReserve.Separate base s)
    (valid : (field s 16).toNat ≤ (field s 8).toNat) (zero : s.reg 2 = 0) :
    ∃ n es, runM X86.fetch Observer.standard n u s = some (output base s,es) ∧
      ∀ e ∈ es, Trace base s e := by
  have room : ProcessorCloneReserve.Room s := ⟨valid,by simp [zero]⟩
  obtain ⟨n,xs,reserve,first⟩ := ProcessorCloneReserve.result base s u loaded pc stack descriptor code slots slotsCode room
  have saved := ProcessorCloneReserve.stack base s
  have regs := ProcessorCloneReserve.bases base s
  have accepted : ProcessorCloneResume.amount (reserved base s) = ProcessorCloneResume.requested (reserved base s) := by
    unfold ProcessorCloneResume.amount ProcessorCloneResume.requested
    rw [saved.2.2.1,saved.2.2.2.1,regs.1]
    bv_omega
  have empty : ProcessorCloneResume.requested (reserved base s) = 0 := by
    unfold ProcessorCloneResume.requested
    rw [saved.2.2.2.1,zero]
  have image := ProcessorCloneReserve.loaded_image base s loaded code
  obtain ⟨ys,resume,middle⟩ := ProcessorCloneResume.zero base (reserved base s) (fun t => u (t+n)) image rfl accepted empty
  obtain ⟨k,zs,ret,last⟩ := ProcessorCopyReturn.result base (returning base s) (fun t => u (t+(n+7))) image rfl
  refine ⟨n+7+k,(xs++ys)++zs,Isa.Link.runM_append (Isa.Link.runM_append reserve resume) ret,?_⟩
  intro e he
  rcases List.mem_append.mp he with early | late
  · rcases List.mem_append.mp early with one | two
    · exact (first e one).elim Or.inl (fun h => Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inl (middle e two)))
  · exact Or.inr (Or.inr (Or.inr (last e late)))

private theorem footprint (base : W) (s : State) (e : Event) (trace : Trace base s e) : Access s e := by
  have frame32 : s.reg 4-152+32 = s.reg 4-120 := by bv_omega
  have frame40 : s.reg 4-152+40 = s.reg 4-112 := by bv_omega
  have frame48 : s.reg 4-152+48 = s.reg 4-104 := by bv_omega
  have frame128 : s.reg 4-152+128 = s.reg 4-24 := by bv_omega
  have frame136 : s.reg 4-152+136 = s.reg 4-16 := by bv_omega
  have frame144 : s.reg 4-152+144 = s.reg 4-8 := by bv_omega
  have frame152 : s.reg 4-152+152 = s.reg 4 := by bv_omega
  have slot16 : s.reg 4-120+16 = s.reg 4-104 := by bv_omega
  have slot8 : s.reg 4-120+8 = s.reg 4-112 := by bv_omega
  rcases trace with ⟨entry,_⟩ | ⟨slots,_⟩ | ⟨resume,_⟩ | ⟨ret,_⟩
  · rcases entry with zero | ⟨size,addr⟩
    · exact Or.inl zero
    · apply Or.inr; refine ⟨size,?_⟩
      cases st : e.isStore <;> simp only [st,Bool.false_eq_true,↓reduceIte] at addr ⊢
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at addr
        rcases addr with eq | eq | eq <;> simp [reads,eq]
      · exact addr
  · rcases slots with zero | ⟨size,addr⟩
    · exact Or.inl zero
    · apply Or.inr; refine ⟨size,?_⟩
      have sp : (ProcessorCloneEnter.output base s).reg 4 = s.reg 4-160 := rfl
      have arg : (ProcessorCloneEnter.output base s).reg 7 = s.reg 4-120 := by simp [ProcessorCloneEnter.output,setAll]
      rw [sp,arg,slot16,slot8] at addr
      cases st : e.isStore <;> simp only [st,Bool.false_eq_true,↓reduceIte] at addr ⊢
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at addr
        rcases addr with eq | eq | eq <;> simp [reads,eq]
      · rw [addr]; simp [addresses]
  · obtain ⟨store,zero | ⟨size,addr⟩⟩ := resume
    · exact Or.inl ⟨zero,store⟩
    · apply Or.inr; refine ⟨size,?_⟩
      have sp : (reserved base s).reg 4 = s.reg 4-152 := rfl
      rw [sp,frame48,frame128,frame32] at addr
      rw [store]
      simp only [Bool.false_eq_true,↓reduceIte]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at addr
      rcases addr with eq | eq | eq <;> simp [reads,eq]
  · obtain ⟨store,zero | ⟨size,addr⟩⟩ := ret
    · exact Or.inl ⟨zero,store⟩
    · apply Or.inr; refine ⟨size,?_⟩
      rw [(returning_stack base s).1,frame32,frame40,frame48,frame136,frame144,frame152] at addr
      rw [store]
      simp only [Bool.false_eq_true,↓reduceIte]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at addr
      rcases addr with eq | eq | eq | eq | eq | eq <;> simp [reads,eq]

theorem result (base : W) (s : State) (u : Nat → Loc → W)
    (loaded : (ProcessorRun.image ProcessorCopy.bs).In base s.mem) (pc : s.rip = base)
    (stack : ProcessorCloneEnter.StackRoom s) (descriptor : ProcessorCloneEnter.DescriptorSeparate s)
    (code : ProcessorCloneEnter.Separate base s)
    (slots : (ProcessorRun.image ProcessorSlots.bs).In (base+992) s.mem)
    (slotsCode : ProcessorCloneReserve.Separate base s)
    (valid : (field s 16).toNat ≤ (field s 8).toNat) (zero : s.reg 2 = 0) :
    ∃ n es, runM X86.fetch Observer.standard n u s = some (exactOutput base s,es) ∧
      ∀ e ∈ es, Access s e ∧ Trace base s e := by
  obtain ⟨n,es,ran,trace⟩ := execution base s u loaded pc stack descriptor code slots slotsCode valid zero
  rw [exact_state] at ran
  exact ⟨n,es,ran,fun e he => ⟨footprint base s e (trace e he),trace e he⟩⟩

#print axioms exact_state
#print axioms restores
#print axioms result
end ProcessorCloneZero
