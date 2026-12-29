-- SPDX-License-Identifier: Apache-2.0
import ProcessorCloneReserve
import ProcessorCloneResume
import ProcessorCopyBody
open Isa Isa.Core
namespace ProcessorCloneWithin
open ProcessorCloneEnter (field addresses)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write
abbrev reserved := ProcessorCloneReserve.output
abbrev prepared (base : W) (s : State) (v : W) := ProcessorCloneResume.output base (reserved base s) v

private theorem reserved_stack (base : W) (s : State) :
    (reserved base s).mem.word ((reserved base s).reg 4+32) 8 0 = field s 0 ∧
    (reserved base s).mem.word ((reserved base s).reg 4+40) 8 0 = field s 8 ∧
    (reserved base s).mem.word ((reserved base s).reg 4+48) 8 0 = field s 16+s.reg 2 ∧
    (reserved base s).mem.word ((reserved base s).reg 4+128) 8 0 = s.reg 2 ∧
    (reserved base s).mem.word ((reserved base s).reg 4+136) 8 0 = s.reg 5 ∧
    (reserved base s).mem.word ((reserved base s).reg 4+144) 8 0 = s.reg 3 ∧
    (reserved base s).mem.word ((reserved base s).reg 4+152) 8 0 = s.mem.word (s.reg 4) 8 0 := by
  have saved := ProcessorCloneEnter.stack base s
  change (ProcessorCloneReserve.memory base s).word (s.reg 4-152+32) 8 0 = _ ∧
    (ProcessorCloneReserve.memory base s).word (s.reg 4-152+40) 8 0 = _ ∧
    (ProcessorCloneReserve.memory base s).word (s.reg 4-152+48) 8 0 = _ ∧
    (ProcessorCloneReserve.memory base s).word (s.reg 4-152+128) 8 0 = _ ∧
    (ProcessorCloneReserve.memory base s).word (s.reg 4-152+136) 8 0 = _ ∧
    (ProcessorCloneReserve.memory base s).word (s.reg 4-152+144) 8 0 = _ ∧
    (ProcessorCloneReserve.memory base s).word (s.reg 4-152+152) 8 0 = _
  rw [show s.reg 4-152+32 = s.reg 4-120 by bv_omega,
    show s.reg 4-152+40 = s.reg 4-112 by bv_omega,
    show s.reg 4-152+48 = s.reg 4-104 by bv_omega,
    show s.reg 4-152+128 = s.reg 4-24 by bv_omega,
    show s.reg 4-152+136 = s.reg 4-16 by bv_omega,
    show s.reg 4-152+144 = s.reg 4-8 by bv_omega,
    show s.reg 4-152+152 = s.reg 4 by bv_omega]
  unfold ProcessorCloneReserve.memory
  refine ⟨?_,?_,ProcessorRun.word_write _ _ _,?_,?_,?_,?_⟩
  · rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    exact saved.2.2.2.2.2.2.1
  · rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    exact saved.2.2.2.2.2.2.2.1
  · rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    exact saved.2.2.1
  · rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    exact saved.2.1
  · rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    exact saved.1
  · rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    exact saved.2.2.2.2.2.2.2.2.2.2

private theorem reserved_bases (base : W) (s : State) :
    (reserved base s).reg 5 = field s 16 ∧ (reserved base s).reg 3 = s.reg 6 := by
  simp [reserved,ProcessorCloneReserve.output,ProcessorCloneReserve.entered,ProcessorCloneEnter.output,setAll]

private theorem selected_values (base : W) (s : State) :
    ProcessorCloneResume.amount (reserved base s) = s.reg 2 ∧
    ProcessorCloneResume.requested (reserved base s) = s.reg 2 ∧
    ProcessorCloneResume.pointer (reserved base s) = field s 0 := by
  have stack := reserved_stack base s
  have regs := reserved_bases base s
  unfold ProcessorCloneResume.amount ProcessorCloneResume.requested ProcessorCloneResume.pointer
  rw [stack.2.2.1,regs.1,stack.2.2.2.1,stack.1]
  refine ⟨?_,rfl,rfl⟩
  bv_omega

theorem prepared_values (base : W) (s : State) (v : W) :
    (prepared base s v).reg 0 = s.reg 2 <<< (3 : Nat) ∧
    (prepared base s v).reg 1 = field s 16*8+(field s 0+0) ∧
    (prepared base s v).reg 3 = s.reg 6 ∧
    (prepared base s v).reg 4 = s.reg 4-152 ∧
    (prepared base s v).mem = (reserved base s).mem := by
  have values := selected_values base s
  have regs := reserved_bases base s
  simp only [prepared,ProcessorCloneResume.output,setAll,Nat.reduceEqDiff,↓reduceIte,values.1,values.2.2,regs.1,regs.2]
  exact ⟨trivial,trivial,trivial,rfl,trivial⟩

private theorem reserved_image (base : W) (s : State)
    (image : (ProcessorRun.image ProcessorCopy.bs).In base s.mem) (code : ProcessorCloneEnter.Separate base s) :
    (ProcessorRun.image ProcessorCopy.bs).In base (reserved base s).mem := by
  intro i v hv
  have bound : i < ProcessorCopy.bs.length := List.getElem?_eq_some_iff.mp hv |>.1
  change (ProcessorCloneReserve.memory base s) (base+BitVec.ofNat 64 i) = v
  unfold ProcessorCloneReserve.memory
  simp only [Mem.write]
  rw [ite_eq_right (Nat.not_lt.mpr (code _ (by simp [addresses]) i bound))]
  exact ProcessorCloneEnter.loaded_image base s image code i v hv


def destination (s : State) : W := field s 16*8+(field s 0+0)
def length (s : State) : Nat := (s.reg 2).toNat*8
def CodeSeparate (base : W) (s : State) : Prop :=
  ∀ i < ProcessorCopy.bs.length, length s ≤ (base+BitVec.ofNat 64 i-destination s).toNat
def StackSeparate (s : State) : Prop :=
  ∀ a ∈ [s.reg 4-120,s.reg 4-112,s.reg 4-104,s.reg 4-16,s.reg 4-8,s.reg 4],
    ∀ j < 8, length s ≤ (a+BitVec.ofNat 64 j-destination s).toNat

theorem byte_count (s : State) (hi : (s.reg 2).toNat ≤ 16) :
    (s.reg 2 <<< (3 : Nat)).toNat = length s := by
  simp only [BitVec.toNat_shiftLeft,length]
  omega

private theorem copy_separate (base : W) (s : State) (v : W)
    (hi : (s.reg 2).toNat ≤ 16) (code : CodeSeparate base s) (stack : StackSeparate s) :
    ProcessorCopyBody.Separate base (prepared base s v) ∧
    ProcessorCopyFinish.StackSeparate (prepared base s v) := by
  have p := prepared_values base s v
  have n := byte_count s hi
  constructor
  · intro i bound
    rw [p.1,p.2.1,n]
    exact code i bound
  · intro a ha j hj
    rw [p.1,p.2.1,n]
    rw [p.2.2.2.1] at ha
    have a32 : s.reg 4-152+32 = s.reg 4-120 := by bv_omega
    have a40 : s.reg 4-152+40 = s.reg 4-112 := by bv_omega
    have a48 : s.reg 4-152+48 = s.reg 4-104 := by bv_omega
    have a136 : s.reg 4-152+136 = s.reg 4-16 := by bv_omega
    have a144 : s.reg 4-152+144 = s.reg 4-8 := by bv_omega
    have a152 : s.reg 4-152+152 = s.reg 4 := by bv_omega
    rw [a32,a40,a48,a136,a144,a152] at ha
    exact stack a ha j hj

def Trace (base : W) (s : State) (e : Event) : Prop :=
  (ProcessorCloneEnter.Access s e ∧ (ProcessorRun.image ProcessorCopy.bs).Runs base e) ∨
  (ProcessorSlots.Access (ProcessorCloneEnter.output base s) e ∧ (e.rip-(base+992)).toNat < 24) ∨
  (ProcessorCloneResume.Access (reserved base s) e ∧ (ProcessorRun.image ProcessorCopy.bs).Runs base e) ∨
  (ProcessorCopyBody.Access (prepared base s 0) e ∧ (ProcessorRun.image ProcessorCopy.bs).Runs base e)

private theorem executes (base : W) (s : State) (u : Nat → Loc → W)
    (loaded : (ProcessorRun.image ProcessorCopy.bs).In base s.mem) (pc : s.rip = base)
    (stack : ProcessorCloneEnter.StackRoom s) (descriptor : ProcessorCloneEnter.DescriptorSeparate s)
    (code : ProcessorCloneEnter.Separate base s)
    (slots : (ProcessorRun.image ProcessorSlots.bs).In (base+992) s.mem)
    (slotsCode : ProcessorCloneReserve.Separate base s) (room : ProcessorCloneReserve.Room s)
    (lo : 1 ≤ (s.reg 2).toNat) (hi : (s.reg 2).toNat ≤ 16)
    (copyCode : CodeSeparate base s) (copyStack : StackSeparate s) :
    ∃ n v out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      ProcessorCopyBody.Outcome base (prepared base s v) out ∧
      ∀ e ∈ es, Trace base s e := by
  obtain ⟨n,xs,reserve,first⟩ := ProcessorCloneReserve.result base s u loaded pc stack descriptor code slots slotsCode room
  have values := selected_values base s
  have nonzero : ProcessorCloneResume.requested (reserved base s) ≠ 0 := by
    rw [values.2.1]
    intro zero
    rw [zero] at lo
    exact (by decide : ¬ 1 ≤ (0 : W).toNat) lo
  obtain ⟨ys,resume,middle⟩ := ProcessorCloneResume.result base (reserved base s) (fun t => u (t+n))
    (reserved_image base s loaded code) rfl (values.1.trans values.2.1.symm) nonzero
  let v := u (7+n) 19
  have p := prepared_values base s v
  have count : ((prepared base s v).reg 0).toNat = length s := by rw [p.1,byte_count s hi]
  have afterImage : (ProcessorRun.image ProcessorCopy.bs).In base (prepared base s v).mem := by
    rw [p.2.2.2.2]
    exact reserved_image base s loaded code
  have separate := copy_separate base s v hi copyCode copyStack
  obtain ⟨k,out,zs,copy,answer,last⟩ := ProcessorCopyBody.result base (prepared base s v) (fun t => u (t+(n+10)))
    (by rw [count]; unfold length; omega) (by rw [count]; unfold length; omega)
    afterImage rfl separate.1 separate.2
  refine ⟨n+10+k,v,out,(xs++ys)++zs,Isa.Link.runM_append (Isa.Link.runM_append reserve resume) copy,answer,?_⟩
  intro e he
  rcases List.mem_append.mp he with early | late
  · rcases List.mem_append.mp early with one | two
    · exact (first e one).elim Or.inl (fun h => Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inl (middle e two)))
  · exact Or.inr (Or.inr (Or.inr (last e late)))


def SourceSeparate (s : State) : Prop :=
  ∀ j < length s, ∀ a ∈ addresses s, 8 ≤ (s.reg 6+BitVec.ofNat 64 j-a).toNat

private theorem original_byte (base : W) (s : State) (a : W)
    (separate : ∀ p ∈ addresses s, 8 ≤ (a-p).toNat) :
    (reserved base s).mem a = s.mem a := by
  change (ProcessorCloneReserve.memory base s) a = s.mem a
  unfold ProcessorCloneReserve.memory ProcessorCloneEnter.memory ProcessorCloneEnter.words ProcessorCloneEnter.saved
  simp only [Mem.write]
  rw [ite_eq_right (Nat.not_lt.mpr (separate (s.reg 4-104) (by simp [addresses]))) ]
  rw [ite_eq_right (Nat.not_lt.mpr (separate (s.reg 4-160) (by simp [addresses]))) ]
  rw [ite_eq_right (Nat.not_lt.mpr (separate (s.reg 4-104) (by simp [addresses]))) ]
  rw [ite_eq_right (Nat.not_lt.mpr (separate (s.reg 4-112) (by simp [addresses]))) ]
  rw [ite_eq_right (Nat.not_lt.mpr (separate (s.reg 4-120) (by simp [addresses]))) ]
  rw [ite_eq_right (Nat.not_lt.mpr (separate (s.reg 4-136) (by simp [addresses]))) ]
  rw [ite_eq_right (Nat.not_lt.mpr (separate (s.reg 4-144) (by simp [addresses]))) ]
  rw [ite_eq_right (Nat.not_lt.mpr (separate (s.reg 4-152) (by simp [addresses]))) ]
  rw [ite_eq_right (Nat.not_lt.mpr (separate (s.reg 4-24) (by simp [addresses]))) ]
  rw [ite_eq_right (Nat.not_lt.mpr (separate (s.reg 4-16) (by simp [addresses]))) ]
  rw [ite_eq_right (Nat.not_lt.mpr (separate (s.reg 4-8) (by simp [addresses]))) ]

def Outcome (base : W) (s out : State) : Prop :=
  out.reg 4 = s.reg 4+8 ∧ out.rip = s.mem.word (s.reg 4) 8 0 ∧
  out.reg 0 = field s 0 ∧ out.reg 2 = field s 8 ∧ out.reg 1 = field s 16+s.reg 2 ∧
  out.reg 5 = s.reg 5 ∧ out.reg 3 = s.reg 3 ∧
  ∀ a, out.mem a = if (a-destination s).toNat < length s then
    s.mem (s.reg 6+(a-destination s)) else (ProcessorCloneReserve.memory base s) a

private theorem outcome (base : W) (s out : State) (v : W) (hi : (s.reg 2).toNat ≤ 16)
    (source : SourceSeparate s) (h : ProcessorCopyBody.Outcome base (prepared base s v) out) :
    Outcome base s out := by
  obtain ⟨_,sp,ret,r0,r2,r1,r5,r3,mem⟩ := h
  have p := prepared_values base s v
  have sameSp : (prepared base s v).reg 4 = (reserved base s).reg 4 := rfl
  have saved := reserved_stack base s
  rw [p.2.2.2.1,show s.reg 4-152+160=s.reg 4+8 by bv_omega] at sp
  rw [sameSp,p.2.2.2.2,saved.2.2.2.2.2.2] at ret
  rw [sameSp,p.2.2.2.2,saved.1] at r0
  rw [sameSp,p.2.2.2.2,saved.2.1] at r2
  rw [sameSp,p.2.2.2.2,saved.2.2.1] at r1
  rw [sameSp,p.2.2.2.2,saved.2.2.2.2.1] at r5
  rw [sameSp,p.2.2.2.2,saved.2.2.2.2.2.1] at r3
  refine ⟨sp,ret,r0,r2,r1,r5,r3,?_⟩
  intro a
  have moved := mem a
  rw [p.1,p.2.1,p.2.2.1,p.2.2.2.2,byte_count s hi] at moved
  change out.mem a = if (a-destination s).toNat < length s then
    (reserved base s).mem (s.reg 6+(a-destination s)) else (ProcessorCloneReserve.memory base s) a at moved
  rw [moved]
  split
  · rename_i inside
    apply original_byte
    intro q hq
    have sep := source (a-destination s).toNat inside q hq
    simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using sep
  · rfl

private theorem execution (base : W) (s : State) (u : Nat → Loc → W)
    (loaded : (ProcessorRun.image ProcessorCopy.bs).In base s.mem) (pc : s.rip = base)
    (stack : ProcessorCloneEnter.StackRoom s) (descriptor : ProcessorCloneEnter.DescriptorSeparate s)
    (code : ProcessorCloneEnter.Separate base s)
    (slots : (ProcessorRun.image ProcessorSlots.bs).In (base+992) s.mem)
    (slotsCode : ProcessorCloneReserve.Separate base s) (room : ProcessorCloneReserve.Room s)
    (lo : 1 ≤ (s.reg 2).toNat) (hi : (s.reg 2).toNat ≤ 16)
    (copyCode : CodeSeparate base s) (copyStack : StackSeparate s) (source : SourceSeparate s) :
    ∃ n v out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      ProcessorCopyBody.Outcome base (prepared base s v) out ∧ Outcome base s out ∧
      ∀ e ∈ es, Trace base s e := by
  obtain ⟨n,v,out,es,ran,answer,trace⟩ := executes base s u loaded pc stack descriptor code slots slotsCode room lo hi copyCode copyStack
  exact ⟨n,v,out,es,ran,answer,outcome base s out v hi source answer,trace⟩


def reads (s : State) : List W :=
  [s.reg 7,s.reg 7+8,s.reg 7+16,s.reg 4-160,s.reg 4-120,s.reg 4-112,s.reg 4-104,s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4]
def Footprint (s : State) (e : Event) : Prop :=
  (e.size = 0 ∧ e.isStore = false) ∨
  (e.size = 8 ∧ e.addr ∈ if e.isStore then addresses s else reads s) ∨
  (0 < e.size ∧ e.size ≤ 32 ∧ (e.addr-(if e.isStore then destination s else s.reg 6)).toNat+e.size ≤ length s)

theorem footprint (base : W) (s : State) (e : Event) (hi : (s.reg 2).toNat ≤ 16)
    (trace : Trace base s e) : Footprint s e := by
  have p := prepared_values base s 0
  have frame32 : s.reg 4-152+32 = s.reg 4-120 := by bv_omega
  have frame40 : s.reg 4-152+40 = s.reg 4-112 := by bv_omega
  have frame48 : s.reg 4-152+48 = s.reg 4-104 := by bv_omega
  have frame128 : s.reg 4-152+128 = s.reg 4-24 := by bv_omega
  have frame136 : s.reg 4-152+136 = s.reg 4-16 := by bv_omega
  have frame144 : s.reg 4-152+144 = s.reg 4-8 := by bv_omega
  have frame152 : s.reg 4-152+152 = s.reg 4 := by bv_omega
  have slot16 : s.reg 4-120+16 = s.reg 4-104 := by bv_omega
  have slot8 : s.reg 4-120+8 = s.reg 4-112 := by bv_omega
  rcases trace with ⟨entry,_⟩ | ⟨slots,_⟩ | ⟨resume,_⟩ | ⟨copy,_⟩
  · rcases entry with zero | ⟨size,addr⟩
    · exact Or.inl zero
    · apply Or.inr; apply Or.inl; refine ⟨size,?_⟩
      cases st : e.isStore <;> simp only [st,Bool.false_eq_true,↓reduceIte] at addr ⊢
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at addr
        rcases addr with eq | eq | eq <;> simp [reads,eq]
      · exact addr
  · rcases slots with zero | ⟨size,addr⟩
    · exact Or.inl zero
    · apply Or.inr; apply Or.inl; refine ⟨size,?_⟩
      have sp : (ProcessorCloneEnter.output base s).reg 4 = s.reg 4-160 := rfl
      have arg : (ProcessorCloneEnter.output base s).reg 7 = s.reg 4-120 := by simp [ProcessorCloneEnter.output,setAll]
      rw [sp,arg,slot16,slot8] at addr
      cases st : e.isStore <;> simp only [st,Bool.false_eq_true,↓reduceIte] at addr ⊢
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at addr
        rcases addr with eq | eq | eq <;> simp [reads,eq]
      · rw [addr]; simp [addresses]
  · obtain ⟨store,zero | ⟨size,addr⟩⟩ := resume
    · exact Or.inl ⟨zero,store⟩
    · apply Or.inr; apply Or.inl; refine ⟨size,?_⟩
      have sp : (reserved base s).reg 4 = s.reg 4-152 := rfl
      rw [sp,frame48,frame128,frame32] at addr
      rw [store]
      simp only [Bool.false_eq_true,↓reduceIte]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at addr
      rcases addr with eq | eq | eq <;> simp [reads,eq]
  · rcases copy with copying | returning
    · rcases copying with zero | ⟨lo,upper,span⟩
      · exact Or.inl zero
      · apply Or.inr; apply Or.inr; refine ⟨lo,upper,?_⟩
        rw [p.1,p.2.1,p.2.2.1,byte_count s hi] at span
        exact span
    · obtain ⟨store,zero | ⟨size,addr⟩⟩ := returning
      · exact Or.inl ⟨zero,store⟩
      · apply Or.inr; apply Or.inl; refine ⟨size,?_⟩
        rw [p.2.2.2.1,frame32,frame40,frame48,frame136,frame144,frame152] at addr
        rw [store]
        simp only [Bool.false_eq_true,↓reduceIte]
        simp only [List.mem_cons,List.not_mem_nil,or_false] at addr
        rcases addr with eq | eq | eq | eq | eq | eq <;> simp [reads,eq]


theorem result (base : W) (s : State) (u : Nat → Loc → W)
    (loaded : (ProcessorRun.image ProcessorCopy.bs).In base s.mem) (pc : s.rip = base)
    (stack : ProcessorCloneEnter.StackRoom s) (descriptor : ProcessorCloneEnter.DescriptorSeparate s)
    (code : ProcessorCloneEnter.Separate base s)
    (slots : (ProcessorRun.image ProcessorSlots.bs).In (base+992) s.mem)
    (slotsCode : ProcessorCloneReserve.Separate base s) (room : ProcessorCloneReserve.Room s)
    (lo : 1 ≤ (s.reg 2).toNat) (hi : (s.reg 2).toNat ≤ 16)
    (copyCode : CodeSeparate base s) (copyStack : StackSeparate s) (source : SourceSeparate s) :
    ∃ n v out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      ProcessorCopyBody.Outcome base (prepared base s v) out ∧ Outcome base s out ∧
      ∀ e ∈ es, Footprint s e ∧ Trace base s e := by
  obtain ⟨n,v,out,es,ran,exactState,answer,trace⟩ := execution base s u loaded pc stack descriptor code slots slotsCode room lo hi copyCode copyStack source
  exact ⟨n,v,out,es,ran,exactState,answer,fun e he => ⟨footprint base s e hi (trace e he),trace e he⟩⟩

#print axioms result
#print axioms footprint
end ProcessorCloneWithin
