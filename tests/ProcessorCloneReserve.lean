-- SPDX-License-Identifier: Apache-2.0
import ProcessorCloneEnter
import ProcessorSlots
open Isa Isa.Core
namespace ProcessorCloneReserve
open ProcessorCloneEnter (field addresses)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write

def entered := ProcessorCloneEnter.output

def Room (s : State) : Prop :=
  (field s 16).toNat ≤ (field s 8).toNat ∧
  (s.reg 2).toNat ≤ (field s 8).toNat-(field s 16).toNat

def Separate (base : W) (s : State) : Prop :=
  ∀ a ∈ addresses s, ∀ i < ProcessorSlots.bs.length, 8 ≤ (base+992+BitVec.ofNat 64 i-a).toNat

def memory (base : W) (s : State) : Mem :=
  (ProcessorCloneEnter.memory base s).write (s.reg 4-104) 8 [field s 16+s.reg 2]
def output (base : W) (s : State) : State :=
  {reg := setAll (entered base s).reg [(0,field s 8-field s 16),(1,field s 16),(2,field s 8),(4,s.reg 4-152),
    (16,Op.eval (.carry 64) (field s 16) (s.reg 2) 0),
    (19,Op.eval (.ovfAdd 64) (field s 16) (s.reg 2) 0),
    (17,W.ofBool (field s 16+s.reg 2=0)),(18,W.ext (field s 16+s.reg 2) 63 1)]
   mem := memory base s
   rip := base+83}

private theorem fields (base : W) (s : State) :
    ProcessorSlots.count (entered base s) = field s 16 ∧
    ProcessorSlots.capacity (entered base s) = field s 8 ∧
    (entered base s).mem.word ((entered base s).reg 4) 8 0 = base+83 := by
  have saved := ProcessorCloneEnter.stack base s
  have a16 : s.reg 4-120+16 = s.reg 4-104 := by bv_omega
  have a8 : s.reg 4-120+8 = s.reg 4-112 := by bv_omega
  change (ProcessorCloneEnter.memory base s).word (s.reg 4-120+16) 8 0 = _ ∧
    (ProcessorCloneEnter.memory base s).word (s.reg 4-120+8) 8 0 = _ ∧
    (ProcessorCloneEnter.memory base s).word (s.reg 4-160) 8 0 = _
  rw [a16,a8]
  exact ⟨saved.2.2.2.2.2.2.2.2.1,saved.2.2.2.2.2.2.2.1,saved.2.2.2.2.2.2.2.2.2.1⟩

private theorem output_exact (base : W) (s : State) :
    ProcessorSlots.output (entered base s) = output base s := by
  obtain ⟨cnt,cap,ret⟩ := fields base s
  have sp : (entered base s).reg 4+8 = s.reg 4-152 := by change s.reg 4-160+8=_; bv_omega
  have addr : (entered base s).reg 7+16 = s.reg 4-104 := by change s.reg 4-120+16=_; bv_omega
  simp only [ProcessorSlots.output,ProcessorSlots.memory,cnt,cap,ret,sp,addr]
  rfl

private theorem entry_image (base : W) (s : State)
    (image : (ProcessorRun.image ProcessorSlots.bs).In (base+992) s.mem) (code : Separate base s) :
    (ProcessorRun.image ProcessorSlots.bs).In (base+992) (entered base s).mem := by
  intro i v hv
  have bound : i < ProcessorSlots.bs.length := List.getElem?_eq_some_iff.mp hv |>.1
  change (ProcessorCloneEnter.memory base s) (base+992+BitVec.ofNat 64 i) = v
  have outside a (ha : a ∈ addresses s) : ¬ (base+992+BitVec.ofNat 64 i-a).toNat < 8 :=
    Nat.not_lt.mpr (code a ha i bound)
  unfold ProcessorCloneEnter.memory ProcessorCloneEnter.words ProcessorCloneEnter.saved
  simp only [Mem.write]
  rw [ite_eq_right (outside (s.reg 4-160) (by simp [addresses]))]
  rw [ite_eq_right (outside (s.reg 4-104) (by simp [addresses]))]
  rw [ite_eq_right (outside (s.reg 4-112) (by simp [addresses]))]
  rw [ite_eq_right (outside (s.reg 4-120) (by simp [addresses]))]
  rw [ite_eq_right (outside (s.reg 4-136) (by simp [addresses]))]
  rw [ite_eq_right (outside (s.reg 4-144) (by simp [addresses]))]
  rw [ite_eq_right (outside (s.reg 4-152) (by simp [addresses]))]
  rw [ite_eq_right (outside (s.reg 4-24) (by simp [addresses]))]
  rw [ite_eq_right (outside (s.reg 4-16) (by simp [addresses]))]
  rw [ite_eq_right (outside (s.reg 4-8) (by simp [addresses]))]
  exact image i v hv

theorem result (base : W) (s : State) (u : Nat → Loc → W)
    (loaded : (ProcessorRun.image ProcessorCopy.bs).In base s.mem) (pc : s.rip = base)
    (stack : ProcessorCloneEnter.StackRoom s) (descriptor : ProcessorCloneEnter.DescriptorSeparate s)
    (code : ProcessorCloneEnter.Separate base s)
    (slots : (ProcessorRun.image ProcessorSlots.bs).In (base+992) s.mem)
    (slotsCode : Separate base s) (room : Room s) :
    ∃ n es, runM X86.fetch Observer.standard n u s = some (output base s,es) ∧
      ∀ e ∈ es, (ProcessorCloneEnter.Access s e ∧ (ProcessorRun.image ProcessorCopy.bs).Runs base e) ∨
        (ProcessorSlots.Access (entered base s) e ∧ (e.rip-(base+992)).toNat < 24) := by
  obtain ⟨n,xs,enter,first⟩ := ProcessorCloneEnter.enters base s u loaded pc stack descriptor code
  obtain ⟨cnt,cap,_⟩ := fields base s
  have ready : ProcessorSlots.Room (entered base s) := by
    change (ProcessorSlots.count (entered base s)).toNat ≤ (ProcessorSlots.capacity (entered base s)).toNat ∧
      (s.reg 2).toNat ≤ (ProcessorSlots.capacity (entered base s)).toNat-(ProcessorSlots.count (entered base s)).toNat
    rwa [cnt,cap]
  have ret : ProcessorSlots.ReturnSeparate (entered base s) := by
    intro j hj
    change 8 ≤ (s.reg 4-160+BitVec.ofNat 64 j-(s.reg 4-120+16)).toNat
    bv_omega
  have slotCode : ProcessorSlots.CodeSeparate (base+992) (entered base s) := by
    intro i hi
    change 8 ≤ (base+992+BitVec.ofNat 64 i-(s.reg 4-120+16)).toNat
    rw [show s.reg 4-120+16=s.reg 4-104 by bv_omega]
    exact slotsCode _ (by simp [addresses]) i hi
  obtain ⟨k,ys,reserve,last⟩ := ProcessorSlots.result (base+992) (entered base s) (fun t => u (t+n))
    (entry_image base s slots slotsCode) rfl ready ret slotCode
  have ran := Isa.Link.runM_append enter reserve
  rw [output_exact] at ran
  refine ⟨n+k,xs++ys,ran,?_⟩
  intro e he
  exact (List.mem_append.mp he).elim (fun h => Or.inl (first e h)) (fun h => Or.inr (last e h))

theorem stack (base : W) (s : State) :
    (output base s).mem.word ((output base s).reg 4+32) 8 0 = field s 0 ∧
    (output base s).mem.word ((output base s).reg 4+40) 8 0 = field s 8 ∧
    (output base s).mem.word ((output base s).reg 4+48) 8 0 = field s 16+s.reg 2 ∧
    (output base s).mem.word ((output base s).reg 4+128) 8 0 = s.reg 2 ∧
    (output base s).mem.word ((output base s).reg 4+136) 8 0 = s.reg 5 ∧
    (output base s).mem.word ((output base s).reg 4+144) 8 0 = s.reg 3 ∧
    (output base s).mem.word ((output base s).reg 4+152) 8 0 = s.mem.word (s.reg 4) 8 0 := by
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


theorem bases (base : W) (s : State) :
    (output base s).reg 5 = field s 16 ∧ (output base s).reg 3 = s.reg 6 := by
  simp [ProcessorCloneReserve.output,ProcessorCloneReserve.entered,ProcessorCloneEnter.output,setAll]


theorem loaded_image (base : W) (s : State)
    (image : (ProcessorRun.image ProcessorCopy.bs).In base s.mem) (code : ProcessorCloneEnter.Separate base s) :
    (ProcessorRun.image ProcessorCopy.bs).In base (output base s).mem := by
  intro i v hv
  have bound : i < ProcessorCopy.bs.length := List.getElem?_eq_some_iff.mp hv |>.1
  change (ProcessorCloneReserve.memory base s) (base+BitVec.ofNat 64 i) = v
  unfold ProcessorCloneReserve.memory
  simp only [Mem.write]
  rw [ite_eq_right (Nat.not_lt.mpr (code _ (by simp [addresses]) i bound))]
  exact ProcessorCloneEnter.loaded_image base s image code i v hv

theorem original_byte (base : W) (s : State) (a : W)
    (separate : ∀ p ∈ addresses s, 8 ≤ (a-p).toNat) :
    (output base s).mem a = s.mem a := by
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

#print axioms result
#print axioms stack
#print axioms loaded_image
end ProcessorCloneReserve
