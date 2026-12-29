-- SPDX-License-Identifier: Apache-2.0
import ProcessorConstantBlocks
open Isa Isa.Core
open ProcessorRun (RunWith move compareState)
namespace ProcessorConstant
set_option maxRecDepth 8192
set_option maxHeartbeats 100000
attribute [local irreducible] Mem.word Mem.write

def Keeps (s out : State) : Prop :=
  ∀ l, l ∉ [0,1,2,3,4,6,7,10,16,17,18,19] → out.reg l = s.reg l

theorem Keeps.trans {s mid out : State} (h : Keeps s mid) (g : Keeps mid out) : Keeps s out :=
  fun l hl => (g l hl).trans (h l hl)

def prepared (base : W) (s : State) := selected base (advance base (entered base s))
def tested (base : W) (s : State) := compared base (prepared base s)
def child (base : W) (s : State) := recurse base (tested base s)
def savedMem (s : State) := s.mem.write (s.reg 4-8) 8 [s.reg 3]
def childMem (base : W) (s : State) := (savedMem s).write (s.reg 4-32) 8 [base+85]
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
  simp (maxSteps := 1000000) [entered,checked,reserved,saved,prepared,advance,selected,move,compareState,arithmetic,pushState,testState,setAll,Nat.reduceEqDiff,↓reduceIte,hl]

theorem child_keeps (base : W) (s : State) : Keeps s (child base s) := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl
  simp (maxSteps := 1000000) [entered,checked,reserved,saved,prepared,child,tested,advance,selected,compared,recurse,move,compareState,arithmetic,pushState,testState,setAll,Nat.reduceEqDiff,↓reduceIte,hl]

@[simp] theorem entered_mem (base : W) (s : State) : (entered base s).mem = (savedMem s) := by
  rfl

@[simp] theorem entered_r4 (base : W) (s : State) : (entered base s).reg 4 = (s.reg 4-24) := by
  change s.reg 4-8-16 = s.reg 4-24
  bv_omega

@[simp] theorem entered_r3 (base : W) (s : State) : (entered base s).reg 3 = (s.reg 3) := by
  rfl

@[simp] theorem entered_r6 (base : W) (s : State) : (entered base s).reg 6 = (s.reg 6) := by
  rfl

@[simp] theorem entered_r7 (base : W) (s : State) : (entered base s).reg 7 = (s.reg 7) := by
  rfl

@[simp] theorem entered_r15 (base : W) (s : State) : (entered base s).reg 15 = (s.reg 15) := by
  rfl

@[simp] theorem prepared_mem (base : W) (s : State) : (prepared base s).mem = (savedMem s) := by
  rfl

@[simp] theorem prepared_r4 (base : W) (s : State) : (prepared base s).reg 4 = (s.reg 4-24) := by
  change s.reg 4-8-16 = s.reg 4-24
  bv_omega

@[simp] theorem prepared_r3 (base : W) (s : State) : (prepared base s).reg 3 = (byte s) := by
  rfl

@[simp] theorem prepared_r6 (base : W) (s : State) : (prepared base s).reg 6 = (s.reg 6-1) := by
  change s.reg 6+(-1) = s.reg 6-1
  bv_omega

@[simp] theorem prepared_r7 (base : W) (s : State) : (prepared base s).reg 7 = (s.reg 7) := by
  rfl

@[simp] theorem prepared_r1 (base : W) (s : State) : (prepared base s).reg 1 = (s.reg 7+1) := by
  rfl

@[simp] theorem prepared_r15 (base : W) (s : State) : (prepared base s).reg 15 = (s.reg 15) := by
  rfl

@[simp] theorem prepared_rip (base : W) (s : State) : (prepared base s).rip = (if (byte s).toNat < 64 then base+46 else base+55) := by
  rfl

@[simp] theorem child_mem (base : W) (s : State) : (child base s).mem = (childMem base s) := by
  change (savedMem s).write (s.reg 4-8-16-8) 8 [base+85] = (savedMem s).write (s.reg 4-32) 8 [base+85]
  congr 1
  bv_omega

@[simp] theorem child_r4 (base : W) (s : State) : (child base s).reg 4 = (s.reg 4-32) := by
  change s.reg 4-8-16-8 = s.reg 4-32
  bv_omega

@[simp] theorem child_r3 (base : W) (s : State) : (child base s).reg 3 = (byte s) := by
  rfl

@[simp] theorem child_r6 (base : W) (s : State) : (child base s).reg 6 = (s.reg 6-1) := by
  change s.reg 6+(-1) = s.reg 6-1
  bv_omega

@[simp] theorem child_r7 (base : W) (s : State) : (child base s).reg 7 = (s.reg 7+1) := by
  rfl

@[simp] theorem child_r15 (base : W) (s : State) : (child base s).reg 15 = (s.reg 15) := by
  rfl

@[simp] theorem child_rip (base : W) (s : State) : (child base s).rip = (base) := by
  rfl

theorem zero_exit (base : W) (s : State) : Exit s (zero base s) ∧ (zero base s).reg 0 = (0) := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · rfl
  · simp [zero,arithmetic,popState,ProcessorRun.zeroState,ProcessorRun.retState,setAll,Nat.reduceEqDiff,↓reduceIte]
  · simp [zero,arithmetic,popState,ProcessorRun.zeroState,ProcessorRun.retState,setAll,Nat.reduceEqDiff,↓reduceIte,BitVec.add_assoc]
  · simp [zero,arithmetic,popState,ProcessorRun.zeroState,ProcessorRun.retState,setAll,Nat.reduceEqDiff,↓reduceIte,BitVec.add_assoc]
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl
    simp (maxSteps := 1000000) [zero,arithmetic,popState,ProcessorRun.zeroState,ProcessorRun.retState,setAll,Nat.reduceEqDiff,↓reduceIte,hl]
  · simp [zero,arithmetic,popState,ProcessorRun.zeroState,ProcessorRun.retState,setAll,Nat.reduceEqDiff,↓reduceIte] <;> bv_omega

theorem positive_exit (base : W) (s : State) : Exit s (positive base s) ∧ (positive base s).reg 0 = (s.reg 3) := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · rfl
  · simp [positive,move,arithmetic,popState,ProcessorRun.retState,setAll,Nat.reduceEqDiff,↓reduceIte]
  · simp [positive,move,arithmetic,popState,ProcessorRun.retState,setAll,Nat.reduceEqDiff,↓reduceIte,BitVec.add_assoc]
  · simp [positive,move,arithmetic,popState,ProcessorRun.retState,setAll,Nat.reduceEqDiff,↓reduceIte,BitVec.add_assoc]
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl
    simp (maxSteps := 1000000) [positive,move,arithmetic,popState,ProcessorRun.retState,setAll,Nat.reduceEqDiff,↓reduceIte,hl]
  · simp [positive,move,arithmetic,popState,ProcessorRun.retState,setAll,Nat.reduceEqDiff,↓reduceIte] <;> bv_omega

theorem negative_exit (base : W) (s : State) : Exit s (negative base s) ∧ (negative base s).reg 0 = (s.reg 3-128) := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · rfl
  · simp [negative,move,arithmetic,popState,ProcessorRun.retState,setAll,Nat.reduceEqDiff,↓reduceIte]
  · simp [negative,move,arithmetic,popState,ProcessorRun.retState,setAll,Nat.reduceEqDiff,↓reduceIte,BitVec.add_assoc]
  · simp [negative,move,arithmetic,popState,ProcessorRun.retState,setAll,Nat.reduceEqDiff,↓reduceIte,BitVec.add_assoc]
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl
    simp (maxSteps := 1000000) [negative,move,arithmetic,popState,ProcessorRun.retState,setAll,Nat.reduceEqDiff,↓reduceIte,hl]
  · simp [negative,move,arithmetic,popState,ProcessorRun.retState,setAll,Nat.reduceEqDiff,↓reduceIte] <;> bv_omega

theorem combine_finish_exit (base : W) (s : State) : Exit s (finished base (combined base s)) ∧ (finished base (combined base s)).reg 0 = ((s.reg 0 <<< 7)+(s.reg 3-128)) := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · rfl
  · simp [finished,combined,move,arithmetic,popState,ProcessorRun.retState,shiftState,setAll,Nat.reduceEqDiff,↓reduceIte]
  · simp [finished,combined,move,arithmetic,popState,ProcessorRun.retState,shiftState,setAll,Nat.reduceEqDiff,↓reduceIte,BitVec.add_assoc]
  · simp [finished,combined,move,arithmetic,popState,ProcessorRun.retState,shiftState,setAll,Nat.reduceEqDiff,↓reduceIte,BitVec.add_assoc]
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl
    simp (maxSteps := 1000000) [finished,combined,move,arithmetic,popState,ProcessorRun.retState,shiftState,setAll,Nat.reduceEqDiff,↓reduceIte,hl]
  · change (s.reg 0 <<< 7)+(s.reg 3+(-128)) = (s.reg 0 <<< 7)+(s.reg 3-128)
    have h : s.reg 3+(-128) = s.reg 3-128 := by bv_omega
    exact congrArg (fun x : W => (s.reg 0 <<< 7)+x) h

@[simp] theorem compared_r3 (base : W) (s : State) : (compared base s).reg 3 = s.reg 3 := rfl
@[simp] theorem compared_r4 (base : W) (s : State) : (compared base s).reg 4 = s.reg 4 := rfl
@[simp] theorem compared_mem (base : W) (s : State) : (compared base s).mem = s.mem := rfl
@[simp] theorem combined_r4 (base : W) (s : State) : (combined base s).reg 4 = s.reg 4 := rfl
@[simp] theorem combined_rip (base : W) (s : State) : (combined base s).rip = base+99 := rfl

theorem compared_keeps (base : W) (s : State) : Keeps s (compared base s) := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl
  simp [compared,compareState,setAll,hl]

@[simp] theorem tested_r3 (base : W) (s : State) : (tested base s).reg 3 = byte s := rfl
-- Compose field equalities instead of reducing the nested concrete register maps.
@[simp] theorem tested_r4 (base : W) (s : State) : (tested base s).reg 4 = s.reg 4-24 :=
  (compared_r4 base (prepared base s)).trans (prepared_r4 base s)
@[simp] theorem tested_mem (base : W) (s : State) : (tested base s).mem = savedMem s := rfl
@[simp] theorem tested_rip (base : W) (s : State) : (tested base s).rip =
    if (byte s).toNat < 128 then base+64 else base+77 := rfl
theorem tested_keeps (base : W) (s : State) : Keeps s (tested base s) :=
  (prepared_keeps base s).trans (compared_keeps base (prepared base s))

end ProcessorConstant

open Isa Isa.Core
namespace ProcessorConstant
set_option maxHeartbeats 2000000
attribute [local irreducible] Mem.word Mem.write

def Room (s : State) (xs : List Byte) : Prop :=
  (s.reg 4).toNat < 2^63 ∧ (s.reg 15).toNat + 32*frames xs ≤ (s.reg 4).toNat+8

def low (s : State) (xs : List Byte) := (s.reg 4).toNat+8-32*frames xs

def pointers (p : W) : List Byte → List W
  | [] => []
  | _::xs => p::pointers (p+1) xs

def Apart (lo hi : Nat) (p : W) (xs : List Byte) :=
  ∀ a ∈ pointers p xs, a.toNat < lo ∨ hi ≤ a.toNat

def Separate (s : State) (xs : List Byte) :=
  Apart (low s xs) (s.reg 4).toNat (s.reg 7) xs

def Allowed (s : State) (xs : List Byte) (e : Event) : Prop :=
  (e.isStore = false ∧ e.size = 0) ∨
  (e.isStore = false ∧ e.size = 1 ∧ e.addr ∈ pointers (s.reg 7) xs) ∨
  (e.size = 8 ∧ low s xs ≤ e.addr.toNat ∧
    e.addr.toNat+8 ≤ (s.reg 4).toNat + (if e.isStore then 0 else 8))

theorem sub_nat (p : W) (n : Nat) (h : n ≤ p.toNat) :
    (p-BitVec.ofNat 64 n).toNat = p.toNat-n := by
  have pbound := p.isLt
  have nbound : n < 2^64 := by omega
  rw [BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt nbound]
  omega

theorem room_entry (s : State) (xs : List Byte) (room : Room s xs) : StackRoom s := by
  have := frames_pos xs
  rcases room with ⟨small,space⟩
  exact ⟨by omega,small,by omega⟩

theorem saved_frame (s : State) (xs : List Byte) (room : Room s xs) :
    StackMemory.Frame (low s xs) (s.reg 4).toNat s.mem (savedMem s) := by
  change StackMemory.Frame (low s xs) (s.reg 4).toNat s.mem (savedMem s)
  apply StackMemory.frame_write
  · have := frames_pos xs
    have room' := (room_entry s xs room).1
    have val : (s.reg 4-8).toNat = (s.reg 4).toNat-8 := sub_nat (s.reg 4) 8 (by omega)
    change low s xs ≤ (s.reg 4-8).toNat
    rw [val]; unfold low; omega
  · have room' := (room_entry s xs room).1
    have val : (s.reg 4-8).toNat = (s.reg 4).toNat-8 := sub_nat (s.reg 4) 8 (by omega)
    change (s.reg 4-8).toNat+8 ≤ (s.reg 4).toNat
    rw [val]; omega
  · exact Nat.le_of_lt (s.reg 4).isLt

theorem bytes_frame (m out : Mem) (p : W) (xs : List Byte) (lo hi : Nat)
    (same : StackMemory.Frame lo hi m out) (apart : Apart lo hi p xs)
    (bytes : Bytes m p xs) : Bytes out p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons b xs ih =>
    refine ⟨?_,ih (p+1) (fun a ha => apart a (List.mem_cons_of_mem p ha)) bytes.2⟩
    exact (same p (apart p (by simp [pointers]))).trans bytes.1

theorem saved_bytes (s : State) (xs : List Byte) (room : Room s xs)
    (sep : Separate s xs) (bytes : Bytes s.mem (s.reg 7) xs) :
    Bytes (savedMem s) (s.reg 7) xs :=
  bytes_frame s.mem (savedMem s) (s.reg 7) xs (low s xs) (s.reg 4).toNat
    (saved_frame s xs room) sep bytes

theorem saved_word (s : State) : (savedMem s).word (s.reg 4-8) 8 0 = s.reg 3 :=
  ProcessorRun.word_write s.mem (s.reg 4-8) (s.reg 3)

theorem saved_return (s : State) : (savedMem s).word (s.reg 4) 8 0 = s.mem.word (s.reg 4) 8 0 := by
  apply ProcessorRun.word_outside
  intro j hj
  have diff : s.reg 4+BitVec.ofNat 64 j-(s.reg 4-8) = BitVec.ofNat 64 (j+8) := by bv_omega
  rw [diff,BitVec.toNat_ofNat]
  omega

theorem child_saved (base : W) (s : State) :
    (childMem base s).word (s.reg 4-8) 8 0 = s.reg 3 := by
  rw [childMem,ProcessorRun.word_outside]
  · exact saved_word s
  · intro j hj
    have diff : s.reg 4-8+BitVec.ofNat 64 j-(s.reg 4-32) = BitVec.ofNat 64 (j+24) := by bv_omega
    rw [diff,BitVec.toNat_ofNat]
    omega

theorem child_return (base : W) (s : State) :
    (childMem base s).word (s.reg 4) 8 0 = s.mem.word (s.reg 4) 8 0 := by
  rw [childMem,ProcessorRun.word_outside]
  · exact saved_return s
  · intro j hj
    have diff : s.reg 4+BitVec.ofNat 64 j-(s.reg 4-32) = BitVec.ofNat 64 (j+32) := by bv_omega
    rw [diff,BitVec.toNat_ofNat]
    omega

theorem word_above (lo hi : Nat) (m out : Mem) (p : W)
    (same : StackMemory.Frame lo hi m out) (above : hi ≤ p.toNat) (small : p.toNat+8 < 2^64) :
    out.word p 8 0 = m.word p 8 0 := by
  apply StackMemory.frame_word lo hi m out p same
  intro j hj
  right
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  have pj : j < 2^64 := by omega
  rw [Nat.mod_eq_of_lt pj,Nat.mod_eq_of_lt (by omega)]
  omega

theorem child_room (base : W) (s : State) (b : Byte) (xs : List Byte)
    (more : ¬ b.toNat < 128) (room : Room s (b::xs)) :
    Room (child base s) xs ∧ low (child base s) xs = low s (b::xs) := by
  have pos := frames_pos xs
  simp only [Room,frames,more,↓reduceIte] at room
  have bound : 32 ≤ (s.reg 4).toNat := by omega
  have val : (s.reg 4-32).toNat = (s.reg 4).toNat-32 := sub_nat (s.reg 4) 32 bound
  simp only [Room,low,child_r4,child_r15,frames,more,↓reduceIte,val]
  omega

theorem child_frame (base : W) (s : State) (b : Byte) (xs : List Byte)
    (more : ¬ b.toNat < 128) (room : Room s (b::xs)) :
    StackMemory.Frame (low s (b::xs)) (s.reg 4).toNat s.mem (childMem base s) := by
  apply StackMemory.frame_trans _ _ _ (savedMem s) _ (saved_frame s (b::xs) room)
  apply StackMemory.frame_write
  · have pos := frames_pos xs
    have room' := room.2
    simp only [frames,more,↓reduceIte] at room'
    have val : (s.reg 4-32).toNat = (s.reg 4).toNat-32 := sub_nat (s.reg 4) 32 (by omega)
    rw [show (s.reg 4-32).toNat = (s.reg 4).toNat-32 from val]
    simp only [low,frames,more,↓reduceIte]
    omega
  · have pos := frames_pos xs
    have room' := room.2
    simp only [frames,more,↓reduceIte] at room'
    have val : (s.reg 4-32).toNat = (s.reg 4).toNat-32 := sub_nat (s.reg 4) 32 (by omega)
    rw [show (s.reg 4-32).toNat = (s.reg 4).toNat-32 from val]
    omega
  · exact Nat.le_of_lt (s.reg 4).isLt

end ProcessorConstant
