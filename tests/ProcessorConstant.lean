-- SPDX-License-Identifier: Apache-2.0
import ProcessorConstantState
open Isa Isa.Core
open ProcessorRun (RunWith)
open ProcessorDecoder
namespace ProcessorConstant
set_option maxHeartbeats 2000000

theorem allow_quiet (s : State) (xs : List Byte) (e : Event) (h : Effects [] [] [] e) : Allowed s xs e := by
  simp only [Effects,ite_self,List.not_mem_nil,and_false,or_false] at h
  exact Or.inl ⟨h.2,h.1⟩

theorem allow_enter (s : State) (xs : List Byte) (room : Room s xs) (e : Event)
    (h : Effects [s.reg 4-8] [] [] e) : Allowed s xs e := by
  rcases h with quiet | h | h
  · exact Or.inl ⟨quiet.2,quiet.1⟩
  · have store : e.isStore = true := by cases b : e.isStore <;> simp [b] at h ⊢
    have addr : e.addr = s.reg 4-8 := by simpa only [store,↓reduceIte,List.mem_singleton] using h.2
    have room' := (room_entry s xs room).1
    have pos := frames_pos xs
    have val : (s.reg 4-8).toNat = (s.reg 4).toNat-8 := sub_nat (s.reg 4) 8 (by omega)
    apply Or.inr ∘ Or.inr
    refine ⟨h.1,?_,?_⟩ <;> rw [addr,val] <;> simp only [store,↓reduceIte,low] <;> omega
  · cases h.2.2

theorem allow_end (s : State) (xs : List Byte) (room : Room s xs) (e : Event)
    (h : Effects [] [] [s.reg 4-8,s.reg 4] e) : Allowed s xs e := by
  rcases h with quiet | h | h
  · exact Or.inl ⟨quiet.2,quiet.1⟩
  · have load : e.isStore = false := by cases b : e.isStore <;> simp [b] at h ⊢
    have addr : e.addr = s.reg 4-8 ∨ e.addr = s.reg 4 := by
      simpa only [load,Bool.false_eq_true,↓reduceIte,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] using h.2
    have room' := (room_entry s xs room).1
    have pos := frames_pos xs
    have val : (s.reg 4-8).toNat = (s.reg 4).toNat-8 := sub_nat (s.reg 4) 8 (by omega)
    apply Or.inr ∘ Or.inr
    rcases addr with addr | addr <;> refine ⟨h.1,?_,?_⟩ <;>
      simp only [addr,val,load,Bool.false_eq_true,↓reduceIte,low] <;> omega
  · cases h.2.2

theorem allow_read (s : State) (b : Byte) (xs : List Byte) (e : Event)
    (h : Effects [] [s.reg 7] [] e) : Allowed s (b::xs) e := by
  rcases h with quiet | h | h
  · exact Or.inl ⟨quiet.2,quiet.1⟩
  · cases b : e.isStore <;> simp [b] at h
  · apply Or.inr ∘ Or.inl
    refine ⟨h.2.1,h.1,?_⟩
    have addr : e.addr = s.reg 7 := List.mem_singleton.mp h.2.2
    exact List.mem_cons.mpr (Or.inl addr)

theorem allow_call (s : State) (b : Byte) (xs : List Byte) (room : Room s (b::xs))
    (more : ¬ b.toNat < 128) (e : Event) (h : Effects [s.reg 4-32] [] [] e) : Allowed s (b::xs) e := by
  rcases h with quiet | h | h
  · exact Or.inl ⟨quiet.2,quiet.1⟩
  · have store : e.isStore = true := by cases b : e.isStore <;> simp [b] at h ⊢
    have addr : e.addr = s.reg 4-32 := by simpa only [store,↓reduceIte,List.mem_singleton] using h.2
    have pos := frames_pos xs
    have space := room.2
    simp only [frames,more,↓reduceIte] at space
    have val : (s.reg 4-32).toNat = (s.reg 4).toNat-32 := sub_nat (s.reg 4) 32 (by omega)
    apply Or.inr ∘ Or.inr
    refine ⟨h.1,?_,?_⟩ <;> simp only [addr,val,store,↓reduceIte,low,frames,more] <;> omega
  · cases h.2.2

theorem allow_child (base : W) (s : State) (b : Byte) (xs : List Byte) (room : Room s (b::xs))
    (more : ¬ b.toNat < 128) (e : Event) (h : Allowed (child base s) xs e) : Allowed s (b::xs) e := by
  rcases h with quiet | h | h
  · exact Or.inl quiet
  · apply Or.inr ∘ Or.inl
    refine ⟨h.1,h.2.1,?_⟩
    exact List.mem_cons_of_mem _ (by simpa only [child_r7] using h.2.2)
  · apply Or.inr ∘ Or.inr
    have lows := (child_room base s b xs more room).2
    have space := room.2
    have pos := frames_pos xs
    simp only [frames,more,↓reduceIte] at space
    have val : (s.reg 4-32).toNat = (s.reg 4).toNat-32 := sub_nat (s.reg 4) 32 (by omega)
    rw [lows,child_r4,val] at h
    exact ⟨h.1,h.2.1,by omega⟩

theorem start_run (base : W) (s : State) (xs : List Byte) (pc : s.rip = base) (room : Room s xs) :
    RunWith (Allowed s xs) (env base) s (entered base s) :=
  (enter_run base s pc (room_entry s xs room)).map (allow_enter s xs room)

theorem prepared_run (base : W) (s : State) (b : Byte) (xs : List Byte) (pc : s.rip = base)
    (room : Room s (b::xs)) (nonempty : s.reg 6 ≠ 0) :
    RunWith (Allowed s (b::xs)) (env base) s (prepared base s) := by
  apply RunWith.trans (start_run base s (b::xs) pc room)
  have next : (entered base s).rip = base+19 := by simp only [entered,nonempty,↓reduceIte]
  apply RunWith.trans ((advance_run base (entered base s) next).map (allow_quiet s (b::xs)))
  have input : (advance base (entered base s)).reg 7 = s.reg 7 := rfl
  exact (select_run base (advance base (entered base s)) rfl).map (by
    intro e he
    rw [input] at he
    exact allow_read s b xs e he)

theorem tested_run (base : W) (s : State) (b : Byte) (xs : List Byte) (pc : s.rip = base)
    (room : Room s (b::xs)) (nonempty : s.reg 6 ≠ 0) (large : ¬ (byte s).toNat < 64) :
    RunWith (Allowed s (b::xs)) (env base) s (tested base s) := by
  have at55 : (prepared base s).rip = base+55 := by rw [prepared_rip,ite_eq_right large]
  exact (prepared_run base s b xs pc room nonempty).trans
    ((compare_run base (prepared base s) at55).map (allow_quiet s (b::xs)))

end ProcessorConstant

open Isa Isa.Core
open ProcessorRun (RunWith)
open ProcessorDecoder
namespace ProcessorConstant
set_option maxHeartbeats 1000000
set_option Elab.async false

set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write
attribute [local irreducible] entered prepared child tested compared combined finished zero positive negative

theorem result_keeps (s out : State) (xs : List Byte) (h : Result s out xs) : Keeps s out := by
  intro l hl
  apply h.2.2.2.2.1
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl ⊢
  exact ⟨hl.1,hl.2.1,hl.2.2.1,hl.2.2.2.2⟩

theorem finish_result (s t out : State) (xs : List Byte) (exit : Exit t out)
    (sp : t.reg 4 = s.reg 4-24)
    (saved : t.mem.word (s.reg 4-8) 8 0 = s.reg 3)
    (ret : t.mem.word (s.reg 4) 8 0 = s.mem.word (s.reg 4) 8 0)
    (keeps : Keeps s t) (frame : StackMemory.Frame (low s xs) (s.reg 4).toNat s.mem t.mem)
    (value : (out.reg 0).toNat = RuntimeConstant.constant_bits (xs.map BitVec.toNat)) : Result s out xs := by
  have p8 : t.reg 4+16 = s.reg 4-8 := by rw [sp]; bv_omega
  have p0 : t.reg 4+24 = s.reg 4 := by rw [sp]; bv_omega
  have p32 : t.reg 4+32 = s.reg 4+8 := by rw [sp]; bv_omega
  have restore : out.reg 3 = s.reg 3 := by rw [exit.2.1,p8,saved]
  refine ⟨value,restore,exit.2.2.1.trans p32,?_,?_,?_⟩
  · rw [exit.2.2.2.1,p0,ret]
  · intro l hl
    by_cases three : l = 3
    · simpa only [three] using restore
    · apply Keeps.trans keeps exit.2.2.2.2 l
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl ⊢
      exact ⟨hl.1,hl.2.1,hl.2.2.1,three,hl.2.2.2⟩
  · change StackMemory.Frame (low s xs) (s.reg 4).toNat s.mem out.mem
    rw [exit.1]
    exact frame

private theorem exit_slots (p : W) : [p-24+16,p-24+24] = [p-8,p] := by
  have a : p-24+16 = p-8 := by bv_omega
  have b : p-24+24 = p := by bv_omega
  rw [a,b]

private theorem call_slot (p : W) : p-24-8 = p-32 := by bv_omega
private theorem return_slot (p : W) : p-32+8 = p-24 := by bv_omega

private theorem resume_result (base : W) (s out : State) (b : Byte) (xs : List Byte)
    (room : Room s (b::xs)) (last : ¬ b.toNat < 128) (head : byte s = b.setWidth 64)
    (result : Result (child base s) out xs) :
    Result s (finished base (combined base out)) (b::xs) := by
  have small : ¬ b.toNat < 64 := by omega
  have bounds := child_room base s b xs last room
  have cframe := child_frame base s b xs last room
  have backsp : out.reg 4 = s.reg 4-24 := by rw [result.2.2.1,child_r4]; exact return_slot _
  have ex := combine_finish_exit base out
  have same : StackMemory.Frame (low (child base s) xs) ((child base s).reg 4).toNat (childMem base s) out.mem := by
    have h := result.2.2.2.2.2
    change StackMemory.Frame (low (child base s) xs) ((child base s).reg 4).toNat (child base s).mem out.mem at h
    rw [child_mem] at h
    exact h
  have pos := frames_pos xs
  have space := room.2
  simp only [frames,last,↓reduceIte] at space
  have val : (s.reg 4-32).toNat = (s.reg 4).toNat-32 := sub_nat (s.reg 4) 32 (by omega)
  have savedAfter : out.mem.word (s.reg 4-8) 8 0 = s.reg 3 := by
    rw [word_above _ _ _ _ _ same]
    · exact child_saved base s
    · rw [child_r4,val]
      have val8 : (s.reg 4-8).toNat = (s.reg 4).toNat-8 := sub_nat (s.reg 4) 8 (by omega)
      rw [val8]; omega
    · have val8 : (s.reg 4-8).toNat = (s.reg 4).toNat-8 := sub_nat (s.reg 4) 8 (by omega)
      rw [val8]; have := room.1; omega
  have retAfter : out.mem.word (s.reg 4) 8 0 = s.mem.word (s.reg 4) 8 0 := by
    rw [word_above _ _ _ _ _ same]
    · exact child_return base s
    · rw [child_r4,val]; omega
    · have := room.1; omega
  have frame : StackMemory.Frame (low s (b::xs)) (s.reg 4).toNat s.mem out.mem := by
    apply StackMemory.frame_trans _ _ _ _ _ cframe
    apply StackMemory.frame_widen _ _ _ _ _ _ (by rw [bounds.2]; exact Nat.le_refl _) (by rw [child_r4,val]; omega) same
  apply finish_result s out _ (b::xs) ex.1 backsp savedAfter retAfter
    ((child_keeps base s).trans (result_keeps _ _ _ result)) frame
  rw [ex.2,BitVec.toNat_add,BitVec.toNat_shiftLeft,result.1,result.2.1,child_r3,head,BitVec.toNat_sub]
  rw [BitVec.toNat_setWidth_of_le (by decide)]
  simp only [List.map_cons,RuntimeConstant.constant_bits,RuntimeConstant.ltb,Bool.cond_eq_ite,decide_eq_true_eq,small,last,↓reduceIte]
  rw [Nat.shiftLeft_eq]
  change (_ * 128 % 2^64 + (2^64-128+b.toNat)%2^64)%2^64 = _
  have bbound := b.isLt
  have minus : (2^64-128+b.toNat)%2^64 = b.toNat-128 := by omega
  rw [minus]

private theorem empty_result (base : W) (s : State) (pc : s.rip = base)
    (length : (s.reg 6).toNat = 0) (room : Room s []) :
    ∃ out, RunWith (Allowed s []) (env base) s out ∧ Result s out [] := by
  have empty : s.reg 6 = 0 := by apply BitVec.eq_of_toNat_eq; exact length
  have nextPc : (entered base s).rip = base+29 := by simp only [entered,empty,↓reduceIte]
  have after := zero_run base (entered base s) nextPc
  have slots : [(entered base s).reg 4+16,(entered base s).reg 4+24] = [s.reg 4-8,s.reg 4] := by
    rw [entered_r4]; exact exit_slots _
  rw [slots] at after
  refine ⟨zero base (entered base s),(start_run base s [] pc room).trans (after.map (allow_end s [] room)),?_⟩
  have ex := zero_exit base (entered base s)
  apply finish_result s (entered base s) _ [] ex.1 (entered_r4 base s)
    (by rw [entered_mem]; exact saved_word s) (by rw [entered_mem]; exact saved_return s)
    (entered_keeps base s) (by rw [entered_mem]; exact saved_frame s [] room)
  rw [ex.2]
  rfl

private theorem positive_result (base : W) (s : State) (b : Byte) (xs : List Byte) (pc : s.rip = base)
    (room : Room s (b::xs)) (nonempty : s.reg 6 ≠ 0) (head : byte s = b.setWidth 64) (small : b.toNat < 64) :
    ∃ out, RunWith (Allowed s (b::xs)) (env base) s out ∧ Result s out (b::xs) := by
  have bnat : (byte s).toNat = b.toNat := by rw [head]; exact BitVec.toNat_setWidth_of_le (by decide)
  have initial := prepared_run base s b xs pc room nonempty
  have endslots : [(prepared base s).reg 4+16,(prepared base s).reg 4+24] = [s.reg 4-8,s.reg 4] := by
    rw [prepared_r4]; exact exit_slots _
  have nextPc : (prepared base s).rip = base+46 := by rw [prepared_rip,bnat,ite_eq_left small]
  have after := positive_run base (prepared base s) nextPc
  rw [endslots] at after
  refine ⟨positive base (prepared base s),initial.trans (after.map (allow_end s (b::xs) room)),?_⟩
  have ex := positive_exit base (prepared base s)
  apply finish_result s (prepared base s) _ (b::xs) ex.1 (prepared_r4 base s)
    (by rw [prepared_mem]; exact saved_word s) (by rw [prepared_mem]; exact saved_return s)
    (prepared_keeps base s) (by rw [prepared_mem]; exact saved_frame s (b::xs) room)
  rw [ex.2,prepared_r3,bnat]
  simp only [List.map_cons,RuntimeConstant.constant_bits,RuntimeConstant.ltb,Bool.cond_eq_ite,decide_eq_true_eq,small,↓reduceIte]

private theorem negative_result (base : W) (s : State) (b : Byte) (xs : List Byte) (pc : s.rip = base)
    (room : Room s (b::xs)) (nonempty : s.reg 6 ≠ 0) (head : byte s = b.setWidth 64) (small : ¬ b.toNat < 64) (last : b.toNat < 128) :
    ∃ out, RunWith (Allowed s (b::xs)) (env base) s out ∧ Result s out (b::xs) := by
  have bnat : (byte s).toNat = b.toNat := by rw [head]; exact BitVec.toNat_setWidth_of_le (by decide)
  have checkedRun := tested_run base s b xs pc room nonempty (by rw [bnat]; exact small)
  have treg : (tested base s).reg 3 = byte s := tested_r3 base s
  have tsp : (tested base s).reg 4 = s.reg 4-24 := tested_r4 base s
  have tmem : (tested base s).mem = savedMem s := tested_mem base s
  have tkeeps : Keeps s (tested base s) := tested_keeps base s
  have tslots : [(tested base s).reg 4+16,(tested base s).reg 4+24] = [s.reg 4-8,s.reg 4] := by rw [tsp]; exact exit_slots _
  have nextPc : (tested base s).rip = base+64 := by rw [tested_rip,bnat,ite_eq_left last]
  have after := negative_run base (tested base s) nextPc
  rw [tslots] at after
  refine ⟨negative base (tested base s),checkedRun.trans (after.map (allow_end s (b::xs) room)),?_⟩
  have ex := negative_exit base (tested base s)
  apply finish_result s (tested base s) _ (b::xs) ex.1 tsp (by rw [tmem]; exact saved_word s) (by rw [tmem]; exact saved_return s)
    tkeeps (by rw [tmem]; exact saved_frame s (b::xs) room)
  rw [ex.2,treg,head,BitVec.toNat_sub]
  simp only [List.map_cons,RuntimeConstant.constant_bits,RuntimeConstant.ltb,Bool.cond_eq_ite,decide_eq_true_eq,small,last,↓reduceIte]
  rw [BitVec.toNat_setWidth_of_le (by decide)]
  change (2^64-128+b.toNat)%2^64 = (b.toNat+2^64-128)%2^64
  congr 1; omega

private theorem recursive_result (base : W) (s : State) (b : Byte) (xs : List Byte) (pc : s.rip = base)
    (room : Room s (b::xs)) (nonempty : s.reg 6 ≠ 0) (head : byte s = b.setWidth 64) (small : ¬ b.toNat < 64) (last : ¬ b.toNat < 128)
    (length : (s.reg 6).toNat = (b::xs).length) (sep : Separate s (b::xs))
    (bytes : Bytes s.mem (s.reg 7) (b::xs))
    (ih : ∀ s : State, s.rip = base → (s.reg 6).toNat = xs.length → Room s xs → Separate s xs →
      Bytes s.mem (s.reg 7) xs → ∃ out, RunWith (Allowed s xs) (env base) s out ∧ Result s out xs) :
    ∃ out, RunWith (Allowed s (b::xs)) (env base) s out ∧ Result s out (b::xs) := by
  have bnat : (byte s).toNat = b.toNat := by rw [head]; exact BitVec.toNat_setWidth_of_le (by decide)
  have checkedRun := tested_run base s b xs pc room nonempty (by rw [bnat]; exact small)
  have tsp : (tested base s).reg 4 = s.reg 4-24 := tested_r4 base s
  have nextPc : (tested base s).rip = base+77 := by rw [tested_rip,bnat,ite_eq_right last]
  have call := recurse_run base (tested base s) nextPc
  have callslot : (tested base s).reg 4-8 = s.reg 4-32 := by rw [tsp]; exact call_slot _
  rw [callslot] at call
  have begun : RunWith (Allowed s (b::xs)) (env base) s (child base s) := by
    simpa only [child] using checkedRun.trans (call.map (allow_call s b xs room last))
  have bounds := child_room base s b xs last room
  have cframe := child_frame base s b xs last room
  have cbytes := (bytes_frame _ _ _ _ _ _ cframe sep bytes).2
  have csep : Separate (child base s) xs := by
    intro a ha
    rw [child_r7] at ha
    have old := sep a (List.mem_cons_of_mem _ ha)
    rw [bounds.2,child_r4]
    have pos := frames_pos xs
    have space := room.2
    simp only [frames,last,↓reduceIte] at space
    have val : (s.reg 4-32).toNat = (s.reg 4).toNat-32 := sub_nat (s.reg 4) 32 (by omega)
    rw [val]
    exact old.elim Or.inl (fun h => Or.inr (by omega))
  have clen : ((child base s).reg 6).toNat = xs.length := by
    rw [child_r6]
    have val := sub_nat (s.reg 6) 1 (by simp only [List.length_cons] at length; omega)
    change (s.reg 6-1).toNat = xs.length
    rw [show (s.reg 6-1).toNat = (s.reg 6).toNat-1 from val,length]
    simp
  obtain ⟨out,ran,result⟩ := ih (child base s) (child_rip base s) clen bounds.1 csep (by simpa only [child_r7,child_mem] using cbytes)
  have backpc : out.rip = base+85 := by
    rw [result.2.2.2.1,child_mem,child_r4,childMem,ProcessorRun.word_write]
  have backsp : out.reg 4 = s.reg 4-24 := by rw [result.2.2.1,child_r4]; exact return_slot _
  have after1 := combine_run base out backpc
  have after2 := finish_run base (combined base out) (combined_rip base out)
  have slots : [(combined base out).reg 4+16,(combined base out).reg 4+24] = [s.reg 4-8,s.reg 4] := by
    rw [combined_r4]
    rw [backsp]; exact exit_slots _
  rw [slots] at after2
  refine ⟨finished base (combined base out),
    (begun.trans (ran.map (allow_child base s b xs room last))).trans
      ((after1.map (allow_quiet s (b::xs))).trans (after2.map (allow_end s (b::xs) room))),?_⟩
  exact resume_result base s out b xs room last head result

theorem exists_run (base : W) (s : State) (xs : List Byte) (pc : s.rip = base)
    (length : (s.reg 6).toNat = xs.length) (room : Room s xs) (sep : Separate s xs)
    (bytes : Bytes s.mem (s.reg 7) xs) :
    ∃ out, RunWith (Allowed s xs) (env base) s out ∧ Result s out xs := by
  induction xs generalizing s with
  | nil => exact empty_result base s pc length room
  | cons b xs ih =>
    have nonempty : s.reg 6 ≠ 0 := by intro z; rw [z] at length; change 0 = xs.length+1 at length; omega
    have head : byte s = b.setWidth 64 := congrArg (BitVec.setWidth 64) (saved_bytes s (b::xs) room sep bytes).1
    by_cases small : b.toNat < 64
    · exact positive_result base s b xs pc room nonempty head small
    by_cases last : b.toNat < 128
    · exact negative_result base s b xs pc room nonempty head small last
    exact recursive_result base s b xs pc room nonempty head small last length sep bytes ih

end ProcessorConstant

open Isa Isa.Core
open ProcessorDecoder
namespace ProcessorConstant
set_option maxHeartbeats 2000000

def CodeSeparate (base : W) (s : State) (xs : List Byte) : Prop :=
  ∀ i < bs.length, (base+BitVec.ofNat 64 i).toNat < low s xs ∨
    (s.reg 4).toNat ≤ (base+BitVec.ofNat 64 i).toNat

theorem stores_miss (base : W) (s : State) (xs : List Byte) (room : Room s xs)
    (code : CodeSeparate base s xs) (e : Event) (h : Allowed s xs e) :
    Isa.Link.Misses (ProcessorRun.image bs) base e := by
  intro store i hi
  rcases h with quiet | byte | word
  · simp only [store,Bool.true_eq_false,false_and] at quiet
  · simp only [store,Bool.true_eq_false,false_and] at byte
  · have outside := code i hi
    have bound := (base+BitVec.ofNat 64 i).isLt
    have address := e.addr.isLt
    have user := room.1
    simp only [store,↓reduceIte,Nat.add_zero] at word
    change ¬ (base+BitVec.ofNat 64 i-e.addr).toNat < e.size
    rw [BitVec.toNat_sub,word.1]
    omega

theorem result (base : W) (s : State) (xs : List Byte) (u : Nat → Loc → W)
    (loaded : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base)
    (length : (s.reg 6).toNat = xs.length) (room : Room s xs) (sep : Separate s xs)
    (bytes : Bytes s.mem (s.reg 7) xs) (code : CodeSeparate base s xs) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      Result s out xs ∧ ∀ e ∈ es, Allowed s xs e ∧ (ProcessorRun.image bs).Runs base e := by
  obtain ⟨out,ran,answer⟩ := exists_run base s xs pc length room sep bytes
  obtain ⟨n,es,run,events⟩ := ran u
  exact ⟨n,out,es,ProcessorRun.run_loaded bs base Observer.standard n u s out es loaded run
      (fun e he => stores_miss base s xs room code e (events e he)),answer,
    fun e he => ⟨events e he,ProcessorRun.run_inside bs base Observer.standard n u s out es run e he⟩⟩

theorem input_preserved (s out : State) (xs : List Byte)
    (sep : Separate s xs) (bytes : Bytes s.mem (s.reg 7) xs) (result : Result s out xs) :
    Bytes out.mem (s.reg 7) xs :=
  bytes_frame s.mem out.mem (s.reg 7) xs (low s xs) (s.reg 4).toNat result.2.2.2.2.2 sep bytes

#print axioms exists_run
#print axioms result
#print axioms input_preserved
end ProcessorConstant
