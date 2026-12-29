-- SPDX-License-Identifier: Apache-2.0
import ProcessorImmediateResume
open Isa Isa.Core ProcessorDecoder
namespace ProcessorImmediate
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write

def Allowed (s : State) (xs : List Byte) (e : Event) : Prop :=
  (e.isStore = false ∧ e.size = 0) ∨
  (e.isStore = false ∧ e.size = 1 ∧ e.addr ∈ pointers (pointer s) xs) ∨
  (e.size = 8 ∧ (s.reg 4).toNat-160 ≤ e.addr.toNat ∧ e.addr.toNat+8 ≤ (s.reg 4).toNat) ∨
  (e.isStore = false ∧ e.size = 8 ∧ e.addr ∈ [s.reg 4+72,s.reg 4+80]) ∨
  (e.isStore = false ∧ e.size = 1 ∧ e.addr = s.reg 4+168)

def Inside (base : W) (e : Event) : Prop :=
  (ProcessorRun.image bs).Runs base e ∨ (ProcessorRun.image ProcessorLeb128.bs).Runs (target base) e

theorem allow_entry (s : State) (xs : List Byte) (room : Room s) (e : Event) (h : EntryAccess s e) : Allowed s xs e := by
  rcases h with quiet | words | store
  · exact Or.inl quiet
  · exact Or.inr (Or.inr (Or.inr (Or.inl words)))
  · right; right; left
    have p : (s.reg 4-8).toNat = (s.reg 4).toNat-8 := sub_nat (s.reg 4) 8 (by have := room.2; omega)
    refine ⟨store.2.1,?_,?_⟩ <;> (rw [store.2.2,p]; have := room.2; omega)

theorem allow_decoder (base : W) (s : State) (xs : List Byte) (room : Room s) (e : Event)
    (h : ProcessorLeb128.Allowed (entered base s) xs 4 e) : Allowed s xs e := by
  rcases h with quiet | byte | word
  · exact Or.inl quiet
  · exact Or.inr (Or.inl byte)
  · right; right; left
    have p : (s.reg 4-8).toNat = (s.reg 4).toNat-8 := sub_nat (s.reg 4) 8 (by have := room.2; omega)
    rw [(entered_room base s room).2,entered_sp,p] at word
    refine ⟨word.1,word.2.1,?_⟩
    have upper := word.2.2
    have := room.2
    split at upper <;> omega

theorem allow_resume (s : State) (xs : List Byte) (e : Event) (h : ResumeAccess s e) : Allowed s xs e := by
  rcases h with ⟨no,quiet | byte⟩
  · exact Or.inl ⟨no,quiet⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨no,byte⟩)))

theorem stores_miss (s : State) (xs : List Byte) (origin : W) (bytes : List Byte)
    (room : Room s) (code : CodeSeparate s origin bytes) (e : Event) (h : Allowed s xs e) :
    Isa.Link.Misses (ProcessorRun.image bytes) origin e := by
  intro store i hi
  rcases h with quiet | byte | word | words | opcode
  · simp only [store,Bool.true_eq_false,false_and] at quiet
  · simp only [store,Bool.true_eq_false,false_and] at byte
  · have outside := code i hi
    have bound := (origin+BitVec.ofNat 64 i).isLt
    have address := e.addr.isLt
    have user := room.1
    change ¬ (origin+BitVec.ofNat 64 i-e.addr).toNat < e.size
    rw [BitVec.toNat_sub,word.1]
    omega
  · simp only [store,Bool.true_eq_false,false_and] at words
  · simp only [store,Bool.true_eq_false,false_and] at opcode

theorem result (base : W) (s : State) (xs : List Byte) (u : Nat → Loc → W)
    (loaded : (ProcessorRun.image bs).In base s.mem)
    (decoder : (ProcessorRun.image ProcessorLeb128.bs).In (target base) s.mem)
    (pc : s.rip = base) (len : (length s).toNat = xs.length) (room : Room s)
    (sep : Separate s xs) (bytes : Bytes s.mem (pointer s) xs)
    (code : CodeSeparate s base bs) (callee : CodeSeparate s (target base) ProcessorLeb128.bs) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      Result base s out xs ∧ ∀ e ∈ es, Allowed s xs e ∧ Inside base e := by
  obtain ⟨n,es,entry,entrySafe⟩ := enter_run base s pc u
  have entryRun := ProcessorRun.run_loaded bs base Observer.standard n u s (entered base s) es loaded entry
    (fun e he => stores_miss s xs base bs room code e (allow_entry s xs room e (entrySafe e he)))
  have calleeLoaded := frame_image s (entered base s).mem (target base) ProcessorLeb128.bs
    (entered_frame base s room) decoder callee
  obtain ⟨k,mid,ds,decoded,answer,decoderSafe⟩ := ProcessorLeb128.u32_result (target base) (entered base s) xs
    (fun t => u (t+n)) calleeLoaded rfl len rfl (entered_room base s room).1
    (entered_separate base s xs room sep) (entered_bytes base s xs room sep bytes) (entered_code base s room callee)
  obtain ⟨out,resumed,contract⟩ := resume base s mid xs room answer
  obtain ⟨j,rs,continued,resumeSafe⟩ := resumed (fun t => u (t+(n+k)))
  have callerLoaded := frame_image s mid.mem base bs (returned_frame base s mid xs room answer) loaded code
  have resumeRun := ProcessorRun.run_loaded bs base Observer.standard j (fun t => u (t+(n+k))) mid out rs
    callerLoaded continued (fun e he => stores_miss s xs base bs room code e (allow_resume s xs e (resumeSafe e he)))
  refine ⟨n+k+j,out,(es++ds)++rs,Isa.Link.runM_append (Isa.Link.runM_append entryRun decoded) resumeRun,contract,?_⟩
  intro e he
  rcases List.mem_append.mp he with before | after
  · rcases List.mem_append.mp before with entryEvent | decoderEvent
    · exact ⟨allow_entry s xs room e (entrySafe e entryEvent),
        Or.inl (ProcessorRun.run_inside bs base Observer.standard n u s _ es entry e entryEvent)⟩
    · exact ⟨allow_decoder base s xs room e (decoderSafe e decoderEvent).1,Or.inr (decoderSafe e decoderEvent).2⟩
  · exact ⟨allow_resume s xs e (resumeSafe e after),
      Or.inl (ProcessorRun.run_inside bs base Observer.standard j (fun t => u (t+(n+k))) mid out rs continued e after)⟩

theorem input_preserved (base : W) (s out : State) (xs : List Byte)
    (sep : Separate s xs) (bytes : Bytes s.mem (pointer s) xs) (answer : Result base s out xs) :
    Bytes out.mem (pointer s) xs := bytes_frame _ _ _ _ _ _ answer.2.2.2.2 sep bytes

#print axioms result
#print axioms input_preserved
end ProcessorImmediate
