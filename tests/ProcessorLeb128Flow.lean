-- SPDX-License-Identifier: Apache-2.0
import ProcessorLeb128Memory
open Isa Isa.Core
open ProcessorRun (RunWith)
open ProcessorDecoder (Effects entered advance savedMem sub_nat pointers)
namespace ProcessorLeb128
set_option maxHeartbeats 1000000

theorem allow_effects (s : State) (xs : List Byte) (depth : Nat) (stores words : List W)
    (hs : ∀ a ∈ stores, low s depth ≤ a.toNat ∧ a.toNat+8 ≤ (s.reg 4).toNat)
    (hw : ∀ a ∈ words, low s depth ≤ a.toNat ∧ a.toNat+8 ≤ (s.reg 4).toNat+8)
    (e : Event) (h : Effects stores (pointers (s.reg 7) xs) words e) : Allowed s xs depth e := by
  rcases h with quiet | word | byte
  · exact Or.inl ⟨quiet.2,quiet.1⟩
  · right; right
    refine ⟨word.1,?_⟩
    cases st : e.isStore
    · have mem : e.addr ∈ words := by simpa only [st,Bool.false_eq_true,↓reduceIte] using word.2
      simpa only [st,Bool.false_eq_true,↓reduceIte] using hw e.addr mem
    · have mem : e.addr ∈ stores := by simpa only [st,↓reduceIte] using word.2
      simpa only [st,↓reduceIte,Nat.add_zero] using hs e.addr mem
  · exact Or.inr (Or.inl ⟨byte.2.1,byte.1,byte.2.2⟩)

theorem allow_quiet (s : State) (xs : List Byte) (depth : Nat) (e : Event)
    (h : Effects [] [] [] e) : Allowed s xs depth e := by
  simp only [Effects,ite_self,List.not_mem_nil,and_false,or_false] at h
  exact Or.inl ⟨h.2,h.1⟩

theorem allow_enter (s : State) (xs : List Byte) (depth : Nat) (room : Room s depth)
    (e : Event) (h : Effects [s.reg 4-8] [] [] e) : Allowed s xs depth e := by
  have space := room.2
  have val : (s.reg 4-8).toNat = (s.reg 4).toNat-8 := sub_nat (s.reg 4) 8 (by omega)
  apply allow_effects s xs depth [s.reg 4-8] [] ?_ (by simp) e
  · rcases h with quiet | word | byte
    · exact Or.inl quiet
    · exact Or.inr (Or.inl word)
    · cases byte.2.2
  · intro a ha
    simp only [List.mem_singleton] at ha
    rw [ha,val]
    unfold low
    omega

theorem allow_end (s : State) (xs : List Byte) (depth : Nat) (room : Room s depth)
    (e : Event) (h : Effects [] [] [s.reg 4-8,s.reg 4] e) : Allowed s xs depth e := by
  have space := room.2
  have val : (s.reg 4-8).toNat = (s.reg 4).toNat-8 := sub_nat (s.reg 4) 8 (by omega)
  apply allow_effects s xs depth [] [s.reg 4-8,s.reg 4] (by simp) ?_ e
  · rcases h with quiet | word | byte
    · exact Or.inl quiet
    · exact Or.inr (Or.inl word)
    · cases byte.2.2
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl <;> simp only [val,low] <;> omega

theorem allow_read (s : State) (b : Byte) (xs : List Byte) (depth : Nat)
    (e : Event) (h : Effects [] [s.reg 7] [] e) : Allowed s (b::xs) depth e := by
  rcases h with quiet | word | byte
  · exact Or.inl ⟨quiet.2,quiet.1⟩
  · cases st : e.isStore <;> simp [st] at word
  · right; left
    refine ⟨byte.2.1,byte.1,?_⟩
    have addr := List.mem_singleton.mp byte.2.2
    exact List.mem_cons.mpr (Or.inl addr)

theorem allow_call (s : State) (xs : List Byte) (depth : Nat) (room : Room s (depth+1))
    (e : Event) (h : Effects [s.reg 4-32,s.reg 4-40] [] [] e) : Allowed s xs (depth+1) e := by
  have space := room.2
  have val32 : (s.reg 4-32).toNat = (s.reg 4).toNat-32 := sub_nat (s.reg 4) 32 (by omega)
  have val40 : (s.reg 4-40).toNat = (s.reg 4).toNat-40 := sub_nat (s.reg 4) 40 (by omega)
  apply allow_effects s xs (depth+1) [s.reg 4-32,s.reg 4-40] [] ?_ (by simp) e
  · rcases h with quiet | word | byte
    · exact Or.inl quiet
    · exact Or.inr (Or.inl word)
    · cases byte.2.2
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl <;> simp only [val32,val40,low] <;> omega

theorem allow_child (base : W) (s : State) (b : Byte) (xs : List Byte) (depth : Nat)
    (room : Room s (depth+1)) (e : Event) (h : Allowed (child base s) xs depth e) :
    Allowed s (b::xs) (depth+1) e := by
  rcases h with quiet | byte | word
  · exact Or.inl quiet
  · right; left
    refine ⟨byte.1,byte.2.1,?_⟩
    exact List.mem_cons_of_mem _ (by simpa only [child_r7] using byte.2.2)
  · right; right
    have lows := (child_room base s depth room).2
    have space := room.2
    have val : (s.reg 4-32).toNat = (s.reg 4).toNat-32 := sub_nat (s.reg 4) 32 (by omega)
    rw [lows,child_r4,val] at word
    exact ⟨word.1,word.2.1,by omega⟩

theorem prepared_tail (base : W) (s : State) (b : Byte) (xs : List Byte) (depth : Nat)
    (nonempty : s.reg 6 ≠ 0) :
    RunWith (Allowed s (b::xs) depth) (env base) (entered base s) (prepared base s) := by
  have next : (entered base s).rip = base+19 := by simp only [entered,nonempty,↓reduceIte]
  apply RunWith.trans ((advance_run base (entered base s) next).map (allow_quiet s (b::xs) depth))
  have input : (advance base (entered base s)).reg 7 = s.reg 7 := rfl
  exact (select_run base (advance base (entered base s)) rfl).map (by
    intro e he
    rw [input] at he
    exact allow_read s b xs depth e he)

theorem recursive_entry (base : W) (s : State) (b : Byte) (xs : List Byte) (depth : Nat)
    (room : Room s (depth+1)) (pc : (boundedInput base s).rip = base+97) :
    RunWith (Allowed s (b::xs) (depth+1)) (env base)
      (boundedInput base s) (entered base (child base s)) := by
  have cr := (child_room base s depth room).1
  have ran := recurse_enter_run base (boundedInput base s) pc (room_entry _ depth cr)
  have slots : [(boundedInput base s).reg 4-8,(boundedInput base s).reg 4-16] = [s.reg 4-32,s.reg 4-40] := by
    rw [boundedInput_r4]
    have a : s.reg 4-24-8 = s.reg 4-32 := by bv_omega
    have b : s.reg 4-24-16 = s.reg 4-40 := by bv_omega
    rw [a,b]
  rw [slots] at ran
  exact ran.map (allow_call s (b::xs) depth room)

end ProcessorLeb128
