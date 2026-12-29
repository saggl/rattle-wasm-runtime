-- SPDX-License-Identifier: Apache-2.0
import ProcessorLeb128State
open Isa Isa.Core
open ProcessorDecoder (savedMem Bytes pointers Apart sub_nat saved_word saved_return word_above bytes_frame StackRoom)
namespace ProcessorLeb128
set_option maxHeartbeats 1000000
attribute [local irreducible] Mem.word Mem.write

theorem room_entry (s : State) (depth : Nat) (room : Room s depth) : StackRoom s := by
  rcases room with ⟨small,space⟩
  exact ⟨by omega,small,by omega⟩

theorem saved_frame (s : State) (depth : Nat) (room : Room s depth) :
    StackMemory.Frame (low s depth) (s.reg 4).toNat s.mem (savedMem s) := by
  have room' := (room_entry s depth room).1
  have val : (s.reg 4-8).toNat = (s.reg 4).toNat-8 := sub_nat (s.reg 4) 8 (by omega)
  apply StackMemory.frame_write
  · change low s depth ≤ (s.reg 4-8).toNat
    rw [val]; unfold low; omega
  · change (s.reg 4-8).toNat+8 ≤ (s.reg 4).toNat
    rw [val]; omega
  · exact Nat.le_of_lt (s.reg 4).isLt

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

theorem child_room (base : W) (s : State) (depth : Nat) (room : Room s (depth+1)) :
    Room (child base s) depth ∧ low (child base s) depth = low s (depth+1) := by
  rcases room with ⟨small,space⟩
  have val : (s.reg 4-32).toNat = (s.reg 4).toNat-32 := sub_nat (s.reg 4) 32 (by omega)
  simp only [Room,low,child_r4,child_r15,val]
  omega

theorem child_frame (base : W) (s : State) (depth : Nat) (room : Room s (depth+1)) :
    StackMemory.Frame (low s (depth+1)) (s.reg 4).toNat s.mem (childMem base s) := by
  apply StackMemory.frame_trans _ _ _ (savedMem s) _ (saved_frame s (depth+1) room)
  have space := room.2
  have val : (s.reg 4-32).toNat = (s.reg 4).toNat-32 := sub_nat (s.reg 4) 32 (by omega)
  apply StackMemory.frame_write
  · rw [val]; simp only [low]; omega
  · rw [val]; omega
  · exact Nat.le_of_lt (s.reg 4).isLt

theorem child_bytes (base : W) (s : State) (b : Byte) (xs : List Byte) (depth : Nat)
    (room : Room s (depth+1)) (sep : Separate s (b::xs) (depth+1))
    (bytes : Bytes s.mem (s.reg 7) (b::xs)) :
    Separate (child base s) xs depth ∧ Bytes (child base s).mem ((child base s).reg 7) xs := by
  have bounds := child_room base s depth room
  have cframe := child_frame base s depth room
  have cbytes := (bytes_frame _ _ _ _ _ _ cframe sep bytes).2
  have space := room.2
  have val : (s.reg 4-32).toNat = (s.reg 4).toNat-32 := sub_nat (s.reg 4) 32 (by omega)
  constructor
  · intro a ha
    rw [child_r7] at ha
    have old := sep a (List.mem_cons_of_mem _ ha)
    change a.toNat < low (child base s) depth ∨ ((child base s).reg 4).toNat ≤ a.toNat
    rw [bounds.2,child_r4,val]
    exact old.elim Or.inl (fun h => Or.inr (by omega))
  · simpa only [child_r7,child_mem] using cbytes

theorem child_bound (base : W) (s : State) : ((child base s).reg 2).toNat = (s.reg 2).toNat/128 := by
  rw [child_r2,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]

theorem child_length (base : W) (s : State) (b : Byte) (xs : List Byte)
    (length : (s.reg 6).toNat = (b::xs).length) : ((child base s).reg 6).toNat = xs.length := by
  rw [child_r6]
  have val : (s.reg 6-1).toNat = (s.reg 6).toNat-1 := sub_nat (s.reg 6) 1 (by simp only [List.length_cons] at length; omega)
  rw [val,length]
  simp

theorem saved_byte (s : State) (b : Byte) (xs : List Byte) (depth : Nat)
    (room : Room s depth) (sep : Separate s (b::xs) depth) (bytes : Bytes s.mem (s.reg 7) (b::xs)) :
    byte s = b.setWidth 64 :=
  congrArg (BitVec.setWidth 64) (bytes_frame _ _ _ _ _ _ (saved_frame s depth room) sep bytes).1

theorem child_parent_frame (base : W) (s out : State) (xs : List Byte) (depth : Nat)
    (room : Room s (depth+1)) (result : Result (child base s) out xs depth) :
    StackMemory.Frame (low s (depth+1)) (s.reg 4).toNat s.mem out.mem ∧
    out.mem.word (s.reg 4-8) 8 0 = s.reg 3 ∧ out.mem.word (s.reg 4) 8 0 = s.mem.word (s.reg 4) 8 0 := by
  have bounds := child_room base s depth room
  have same := result.2.2.2.2.2
  rw [child_mem] at same
  have space := room.2
  have val : (s.reg 4-32).toNat = (s.reg 4).toNat-32 := sub_nat (s.reg 4) 32 (by omega)
  have val8 : (s.reg 4-8).toNat = (s.reg 4).toNat-8 := sub_nat (s.reg 4) 8 (by omega)
  refine ⟨?_,?_,?_⟩
  · apply StackMemory.frame_trans _ _ _ _ _ (child_frame base s depth room)
    apply StackMemory.frame_widen _ _ _ _ _ _ (by rw [bounds.2]; exact Nat.le_refl _) (by rw [child_r4,val]; omega) same
  · rw [word_above _ _ _ _ _ same]
    · exact child_saved base s
    · rw [child_r4,val,val8]; omega
    · rw [val8]; have := room.1; omega
  · rw [word_above _ _ _ _ _ same]
    · exact child_return base s
    · rw [child_r4,val]; omega
    · have := room.1; omega

end ProcessorLeb128
