-- SPDX-License-Identifier: Apache-2.0
import ProcessorLeb128Spec
open Isa Isa.Core
open ProcessorRun (move compareState)
open ProcessorDecoder (saved reserved checked entered advance zero Effects StackRoom
  pushState popState arithmetic testState savedMem Bytes pointers Apart sub_nat saved_word saved_return word_above)
namespace ProcessorLeb128
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write

def prepared (base : W) (s : State) := selected base (advance base (entered base s))
def tested (base : W) (s : State) := terminal base (prepared base s)
def boundedInput (base : W) (s : State) := bounded base (prepared base s)
def child (base : W) (s : State) := callState base (boundedInput base s) 0
def childMem (base : W) (s : State) := (savedMem s).write (s.reg 4-32) 8 [base+109]
def byte (s : State) := ((savedMem s) (s.reg 7)).setWidth 64

def Exit (s out : State) : Prop :=
  out.mem = s.mem ∧ out.reg 3 = s.mem.word (s.reg 4+16) 8 0 ∧
  out.reg 4 = s.reg 4+32 ∧ out.rip = s.mem.word (s.reg 4+24) 8 0 ∧ Keeps s out

theorem entered_keeps (base : W) (s : State) : Keeps s (entered base s) := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl
  simp (maxSteps := 1000000) [entered,checked,reserved,saved,compareState,arithmetic,pushState,testState,setAll,Nat.reduceEqDiff,↓reduceIte,hl]

theorem prepared_keeps (base : W) (s : State) : Keeps s (prepared base s) := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl
  simp (maxSteps := 1000000) [prepared,selected,advance,entered,checked,reserved,saved,compareState,arithmetic,pushState,testState,move,setAll,Nat.reduceEqDiff,↓reduceIte,hl]

theorem child_keeps (base : W) (s : State) : Keeps s (child base s) := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl
  simp (maxSteps := 1000000) [child,boundedInput,bounded,prepared,selected,advance,entered,checked,reserved,saved,callState,shrState,compareState,arithmetic,pushState,testState,move,setAll,Nat.reduceEqDiff,↓reduceIte,hl]

@[simp] theorem prepared_mem (base : W) (s : State) : (prepared base s).mem = savedMem s := rfl

@[simp] theorem prepared_r4 (base : W) (s : State) : (prepared base s).reg 4 = s.reg 4-24 := by
  change s.reg 4-8-16 = s.reg 4-24
  bv_omega

@[simp] theorem prepared_r3 (base : W) (s : State) : (prepared base s).reg 3 = byte s := rfl

@[simp] theorem prepared_r6 (base : W) (s : State) : (prepared base s).reg 6 = s.reg 6-1 := by
  change s.reg 6+(-1) = s.reg 6-1
  bv_omega

@[simp] theorem prepared_r7 (base : W) (s : State) : (prepared base s).reg 7 = s.reg 7 := rfl

@[simp] theorem prepared_r1 (base : W) (s : State) : (prepared base s).reg 1 = s.reg 7+1 := rfl

@[simp] theorem prepared_r2 (base : W) (s : State) : (prepared base s).reg 2 = s.reg 2 := rfl

@[simp] theorem prepared_r15 (base : W) (s : State) : (prepared base s).reg 15 = s.reg 15 := rfl

@[simp] theorem prepared_rip (base : W) (s : State) : (prepared base s).rip = if (byte s).toNat < 128 then base+48 else base+80 := rfl

@[simp] theorem terminal_mem (base : W) (s : State) : (terminal base s).mem = s.mem := rfl

@[simp] theorem terminal_r4 (base : W) (s : State) : (terminal base s).reg 4 = s.reg 4 := rfl

@[simp] theorem bounded_mem (base : W) (s : State) : (bounded base s).mem = s.mem := rfl

@[simp] theorem bounded_r4 (base : W) (s : State) : (bounded base s).reg 4 = s.reg 4 := rfl

@[simp] theorem resumed_mem (base : W) (s : State) : (resumed base s).mem = s.mem := rfl

@[simp] theorem resumed_r4 (base : W) (s : State) : (resumed base s).reg 4 = s.reg 4 := rfl

@[simp] theorem combined_mem (base : W) (s : State) : (combined base s).mem = s.mem := rfl

@[simp] theorem combined_r4 (base : W) (s : State) : (combined base s).reg 4 = s.reg 4 := rfl

@[simp] theorem tested_mem (base : W) (s : State) : (tested base s).mem = savedMem s := rfl

@[simp] theorem tested_r4 (base : W) (s : State) : (tested base s).reg 4 = s.reg 4-24 := (terminal_r4 base (prepared base s)).trans (prepared_r4 base s)

@[simp] theorem tested_r3 (base : W) (s : State) : (tested base s).reg 3 = byte s := rfl

@[simp] theorem tested_r6 (base : W) (s : State) : (tested base s).reg 6 = s.reg 6-1 := by
  change s.reg 6+(-1) = s.reg 6-1
  bv_omega

@[simp] theorem tested_r7 (base : W) (s : State) : (tested base s).reg 7 = s.reg 7 := rfl

@[simp] theorem tested_r1 (base : W) (s : State) : (tested base s).reg 1 = s.reg 7+1 := rfl

@[simp] theorem tested_r2 (base : W) (s : State) : (tested base s).reg 2 = s.reg 2 := rfl

@[simp] theorem tested_r15 (base : W) (s : State) : (tested base s).reg 15 = s.reg 15 := rfl

@[simp] theorem tested_rip (base : W) (s : State) : (tested base s).rip = if (byte s).toNat < (s.reg 2).toNat then base+61 else base+53 := rfl

@[simp] theorem boundedInput_mem (base : W) (s : State) : (boundedInput base s).mem = savedMem s := rfl

@[simp] theorem boundedInput_r4 (base : W) (s : State) : (boundedInput base s).reg 4 = s.reg 4-24 := (bounded_r4 base (prepared base s)).trans (prepared_r4 base s)

@[simp] theorem boundedInput_r3 (base : W) (s : State) : (boundedInput base s).reg 3 = byte s := rfl

@[simp] theorem boundedInput_r6 (base : W) (s : State) : (boundedInput base s).reg 6 = s.reg 6-1 := by
  change s.reg 6+(-1) = s.reg 6-1
  bv_omega

@[simp] theorem boundedInput_r7 (base : W) (s : State) : (boundedInput base s).reg 7 = s.reg 7 := rfl

@[simp] theorem boundedInput_r1 (base : W) (s : State) : (boundedInput base s).reg 1 = s.reg 7+1 := rfl

@[simp] theorem boundedInput_r2 (base : W) (s : State) : (boundedInput base s).reg 2 = s.reg 2 := rfl

@[simp] theorem boundedInput_r15 (base : W) (s : State) : (boundedInput base s).reg 15 = s.reg 15 := rfl

@[simp] theorem boundedInput_rip (base : W) (s : State) : (boundedInput base s).rip = if 128 < (s.reg 2).toNat then base+97 else base+89 := rfl

@[simp] theorem child_mem (base : W) (s : State) : (child base s).mem = childMem base s := by
  change (savedMem s).write (s.reg 4-8-16-8) 8 [base+109] = (savedMem s).write (s.reg 4-32) 8 [base+109]
  congr 1
  bv_omega

@[simp] theorem child_r4 (base : W) (s : State) : (child base s).reg 4 = s.reg 4-32 := by
  change s.reg 4-8-16-8 = s.reg 4-32
  bv_omega

@[simp] theorem child_r3 (base : W) (s : State) : (child base s).reg 3 = byte s := rfl

@[simp] theorem child_r6 (base : W) (s : State) : (child base s).reg 6 = s.reg 6-1 := by
  change s.reg 6+(-1) = s.reg 6-1
  bv_omega

@[simp] theorem child_r7 (base : W) (s : State) : (child base s).reg 7 = s.reg 7+1 := rfl

@[simp] theorem child_r2 (base : W) (s : State) : (child base s).reg 2 = s.reg 2 >>> 7 := rfl

@[simp] theorem child_r15 (base : W) (s : State) : (child base s).reg 15 = s.reg 15 := rfl

@[simp] theorem child_rip (base : W) (s : State) : (child base s).rip = base := rfl

theorem zero_exit (base : W) (s : State) : Exit s (zero base s) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rfl
  · simp [zero,ProcessorRun.zeroState,arithmetic,popState,ProcessorRun.retState,setAll,Nat.reduceEqDiff,↓reduceIte]
  · simp [zero,ProcessorRun.zeroState,arithmetic,popState,ProcessorRun.retState,setAll,Nat.reduceEqDiff,↓reduceIte,BitVec.add_assoc]
  · simp [zero,ProcessorRun.zeroState,arithmetic,popState,ProcessorRun.retState,setAll,Nat.reduceEqDiff,↓reduceIte,BitVec.add_assoc]
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl
    simp (maxSteps := 1000000) [zero,ProcessorRun.zeroState,arithmetic,popState,ProcessorRun.retState,setAll,Nat.reduceEqDiff,↓reduceIte,hl]

theorem success_exit (base : W) (s : State) : Exit s (success base s) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rfl
  · simp [success,move,arithmetic,popState,ProcessorRun.retState,setAll,Nat.reduceEqDiff,↓reduceIte]
  · simp [success,move,arithmetic,popState,ProcessorRun.retState,setAll,Nat.reduceEqDiff,↓reduceIte,BitVec.add_assoc]
  · simp [success,move,arithmetic,popState,ProcessorRun.retState,setAll,Nat.reduceEqDiff,↓reduceIte,BitVec.add_assoc]
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl
    simp (maxSteps := 1000000) [success,move,arithmetic,popState,ProcessorRun.retState,setAll,Nat.reduceEqDiff,↓reduceIte,hl]

theorem finish_exit (base : W) (s : State) : Exit s (finish base s) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rfl
  · simp [finish,move,arithmetic,popState,ProcessorRun.retState,setAll,Nat.reduceEqDiff,↓reduceIte]
  · simp [finish,move,arithmetic,popState,ProcessorRun.retState,setAll,Nat.reduceEqDiff,↓reduceIte,BitVec.add_assoc]
  · simp [finish,move,arithmetic,popState,ProcessorRun.retState,setAll,Nat.reduceEqDiff,↓reduceIte,BitVec.add_assoc]
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl
    simp (maxSteps := 1000000) [finish,move,arithmetic,popState,ProcessorRun.retState,setAll,Nat.reduceEqDiff,↓reduceIte,hl]

@[simp] theorem zero_r0 (base : W) (s : State) : (zero base s).reg 0 = 0 := by
  change (0 : W) ^^^ 0 = 0
  rfl
@[simp] theorem success_r0 (base : W) (s : State) : (success base s).reg 0 = 1 := rfl
@[simp] theorem success_r2 (base : W) (s : State) : (success base s).reg 2 = s.reg 3 := rfl
@[simp] theorem success_r1 (base : W) (s : State) : (success base s).reg 1 = 1 := rfl
@[simp] theorem finish_r0 (base : W) (s : State) : (finish base s).reg 0 = 1 := rfl
@[simp] theorem finish_r2 (base : W) (s : State) : (finish base s).reg 2 = s.reg 2 := rfl
@[simp] theorem finish_r1 (base : W) (s : State) : (finish base s).reg 1 = s.reg 6+1 := rfl
@[simp] theorem resumed_r3 (base : W) (s : State) : (resumed base s).reg 3 = s.reg 3 := rfl
@[simp] theorem resumed_r1 (base : W) (s : State) : (resumed base s).reg 1 = s.reg 2 := rfl
@[simp] theorem resumed_r6 (base : W) (s : State) : (resumed base s).reg 6 = s.reg 1 := rfl
@[simp] theorem combined_r6 (base : W) (s : State) : (combined base s).reg 6 = s.reg 6 := rfl
@[simp] theorem combined_rip (base : W) (s : State) : (combined base s).rip = base+142 := rfl
@[simp] theorem resumed_rip (base : W) (s : State) : (resumed base s).rip =
    if (s.reg 0).toNat % 2^32 = 1 then base+157 else base+123 := rfl

theorem combined_r2 (base : W) (s : State) :
    (combined base s).reg 2 = W.ext ((s.reg 1 <<< 7)+(s.reg 3-128)) 0 32 := by
  simp [combined,shlState,arithmetic32,move,setAll,W.ext]
  bv_omega

theorem terminal_keeps (base : W) (s : State) : Keeps s (terminal base s) := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl
  simp (maxSteps := 1000000) [terminal,compareState,setAll,↓reduceIte,hl]

theorem bounded_keeps (base : W) (s : State) : Keeps s (bounded base s) := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl
  simp (maxSteps := 1000000) [bounded,compareState,setAll,↓reduceIte,hl]

theorem resumed_keeps (base : W) (s : State) : Keeps s (resumed base s) := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl
  simp (maxSteps := 1000000) [resumed,compareState,move,setAll,Nat.reduceEqDiff,↓reduceIte,hl]

theorem combined_keeps (base : W) (s : State) : Keeps s (combined base s) := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl
  simp (maxSteps := 1000000) [combined,shlState,arithmetic32,move,setAll,Nat.reduceEqDiff,↓reduceIte,hl]

end ProcessorLeb128
