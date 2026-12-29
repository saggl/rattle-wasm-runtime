-- SPDX-License-Identifier: Apache-2.0
import ProcessorImmediateBlocks
open Isa Isa.Core ProcessorDecoder
namespace ProcessorImmediate
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write

def Room (s : State) : Prop := (s.reg 4).toNat < 2^63 ∧ (s.reg 15).toNat+160 ≤ (s.reg 4).toNat
def Separate (s : State) (xs : List Byte) := Apart ((s.reg 4).toNat-160) (s.reg 4).toNat (pointer s) xs

def CodeSeparate (s : State) (origin : W) (bytes : List Byte) : Prop :=
  ∀ i < bytes.length, (origin+BitVec.ofNat 64 i).toNat < (s.reg 4).toNat-160 ∨
    (s.reg 4).toNat ≤ (origin+BitVec.ofNat 64 i).toNat

@[simp] theorem entered_sp (base : W) (s : State) : (entered base s).reg 4 = s.reg 4-8 := rfl
@[simp] theorem entered_pointer (base : W) (s : State) : (entered base s).reg 7 = pointer s := rfl
@[simp] theorem entered_length (base : W) (s : State) : (entered base s).reg 6 = length s := rfl
@[simp] theorem entered_limit (base : W) (s : State) : (entered base s).reg 15 = s.reg 15 := rfl
@[simp] theorem entered_bound (base : W) (s : State) : (entered base s).reg 2 = 2^32 := rfl
@[simp] theorem entered_pc (base : W) (s : State) : (entered base s).rip = target base := rfl

theorem entered_frame (base : W) (s : State) (room : Room s) :
    StackMemory.Frame ((s.reg 4).toNat-160) (s.reg 4).toNat s.mem (entered base s).mem := by
  have p : (s.reg 4-8).toNat = (s.reg 4).toNat-8 := sub_nat (s.reg 4) 8 (by have := room.2; omega)
  exact StackMemory.frame_write _ _ s.mem (s.reg 4-8) (base+25) (by rw [p]; omega)
    (by rw [p]; have := room.2; omega) (Nat.le_of_lt (s.reg 4).isLt)

theorem entered_room (base : W) (s : State) (room : Room s) :
    ProcessorLeb128.Room (entered base s) 4 ∧ ProcessorLeb128.low (entered base s) 4 = (s.reg 4).toNat-160 := by
  have p : (s.reg 4-8).toNat = (s.reg 4).toNat-8 := sub_nat (s.reg 4) 8 (by have := room.2; omega)
  simp only [ProcessorLeb128.Room,ProcessorLeb128.low,entered_sp,entered_limit,p]
  constructor
  · constructor <;> (have := room.1; have := room.2; omega)
  · have := room.2; omega

theorem entered_separate (base : W) (s : State) (xs : List Byte) (room : Room s)
    (sep : Separate s xs) : ProcessorLeb128.Separate (entered base s) xs 4 := by
  have p : (s.reg 4-8).toNat = (s.reg 4).toNat-8 := sub_nat (s.reg 4) 8 (by have := room.2; omega)
  rw [ProcessorLeb128.Separate,(entered_room base s room).2]
  intro a ha
  have outside := sep a ha
  rw [entered_sp,p]
  omega

theorem entered_bytes (base : W) (s : State) (xs : List Byte) (room : Room s)
    (sep : Separate s xs) (bytes : Bytes s.mem (pointer s) xs) :
    Bytes (entered base s).mem ((entered base s).reg 7) xs :=
  bytes_frame _ _ _ _ _ _ (entered_frame base s room) sep bytes

theorem frame_image (s : State) (m : Mem) (origin : W) (bytes : List Byte)
    (frame : StackMemory.Frame ((s.reg 4).toNat-160) (s.reg 4).toNat s.mem m)
    (loaded : (ProcessorRun.image bytes).In origin s.mem) (code : CodeSeparate s origin bytes) :
    (ProcessorRun.image bytes).In origin m := by
  intro i b hi
  have small : i < bytes.length := (List.getElem?_eq_some_iff.mp hi).1
  rw [frame _ (code i small)]
  exact loaded i b hi

theorem entered_code (base : W) (s : State) (room : Room s)
    (code : CodeSeparate s (target base) ProcessorLeb128.bs) :
    ProcessorLeb128.CodeSeparate (target base) (entered base s) 4 := by
  have p : (s.reg 4-8).toNat = (s.reg 4).toNat-8 := sub_nat (s.reg 4) 8 (by have := room.2; omega)
  intro i hi
  have outside := code i hi
  rw [(entered_room base s room).2,entered_sp,p]
  omega

theorem returned_frame (base : W) (s out : State) (xs : List Byte) (room : Room s)
    (answer : ProcessorLeb128.U32Result (entered base s) out xs) :
    StackMemory.Frame ((s.reg 4).toNat-160) (s.reg 4).toNat s.mem out.mem := by
  have child := answer.2.2.2.2.2
  have p : (s.reg 4-8).toNat = (s.reg 4).toNat-8 := sub_nat (s.reg 4) 8 (by have := room.2; omega)
  change StackMemory.Frame (ProcessorLeb128.low (entered base s) 4) ((entered base s).reg 4).toNat _ _ at child
  rw [(entered_room base s room).2] at child
  apply StackMemory.frame_trans _ _ _ _ _ (entered_frame base s room)
  exact StackMemory.frame_widen _ _ _ _ _ _ (Nat.le_refl _) (by rw [entered_sp,p]; omega) child

theorem returned_pc (base : W) (s out : State) (xs : List Byte)
    (answer : ProcessorLeb128.U32Result (entered base s) out xs) : out.rip = base+25 := by
  rw [answer.2.2.2.1]
  exact ProcessorRun.word_write _ _ _

theorem returned_sp (base : W) (s out : State) (xs : List Byte)
    (answer : ProcessorLeb128.U32Result (entered base s) out xs) : out.reg 4 = s.reg 4 := by
  rw [answer.2.2.1,entered_sp]
  bv_omega

theorem returned_opcode (base : W) (s out : State) (xs : List Byte) (room : Room s)
    (answer : ProcessorLeb128.U32Result (entered base s) out xs) : out.mem (out.reg 4+168) = s.mem (s.reg 4+168) := by
  rw [returned_sp base s out xs answer]
  apply returned_frame base s out xs room answer
  right
  rw [BitVec.toNat_add]
  have := room.1
  change (s.reg 4).toNat ≤ ((s.reg 4).toNat+168)%2^64
  omega

end ProcessorImmediate
