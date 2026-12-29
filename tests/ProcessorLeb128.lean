-- SPDX-License-Identifier: Apache-2.0
import ProcessorLeb128Flow
open Isa Isa.Core
open ProcessorRun (RunWith)
open ProcessorDecoder (Bytes entered zero savedMem saved_word saved_return)
namespace ProcessorLeb128
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option Elab.async false
attribute [local irreducible] Mem.word Mem.write
attribute [local irreducible] entered prepared resumed combined zero success finish

theorem result_keeps (s out : State) (xs : List Byte) (depth : Nat) (h : Result s out xs depth) : Keeps s out := by
  intro l hl
  apply h.2.2.2.2.1
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl ⊢
  exact ⟨hl.1,hl.2.1,hl.2.2.1,hl.2.2.2.2⟩

private theorem exit_slots (p : W) : [p-24+16,p-24+24] = [p-8,p] := by
  have a : p-24+16 = p-8 := by bv_omega
  have b : p-24+24 = p := by bv_omega
  rw [a,b]

private theorem return_slot (p : W) : p-32+8 = p-24 := by bv_omega

theorem finish_result (s t out : State) (xs : List Byte) (depth : Nat) (exit : Exit t out)
    (sp : t.reg 4 = s.reg 4-24)
    (saved : t.mem.word (s.reg 4-8) 8 0 = s.reg 3)
    (ret : t.mem.word (s.reg 4) 8 0 = s.mem.word (s.reg 4) 8 0)
    (keeps : Keeps s t) (frame : StackMemory.Frame (low s depth) (s.reg 4).toNat s.mem t.mem)
    (value : Answer out (RuntimeLeb128.unsigned (s.reg 2).toNat (xs.map BitVec.toNat))) : Result s out xs depth := by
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
  · rw [exit.1]
    exact frame

private theorem empty_result (base : W) (s : State) (depth : Nat)
    (length : (s.reg 6).toNat = 0) (room : Room s depth) :
    ∃ out, RunWith (Allowed s [] depth) (env base) (entered base s) out ∧ Result s out [] depth := by
  have empty : s.reg 6 = 0 := by apply BitVec.eq_of_toNat_eq; exact length
  have nextPc : (entered base s).rip = base+29 := by simp only [entered,empty,↓reduceIte]
  have after := zero_run base (entered base s) nextPc
  have slots : [(entered base s).reg 4+16,(entered base s).reg 4+24] = [s.reg 4-8,s.reg 4] := by
    rw [ProcessorDecoder.entered_r4]; exact exit_slots _
  rw [slots] at after
  refine ⟨zero base (entered base s),after.map (allow_end s [] depth room),?_⟩
  apply finish_result s (entered base s) _ [] depth (zero_exit base (entered base s)) (ProcessorDecoder.entered_r4 base s)
    (by rw [ProcessorDecoder.entered_mem]; exact saved_word s)
    (by rw [ProcessorDecoder.entered_mem]; exact saved_return s)
    (entered_keeps base s) (by rw [ProcessorDecoder.entered_mem]; exact saved_frame s depth room)
  exact zero_r0 base (entered base s)

private theorem terminal_result (base : W) (s : State) (b : Byte) (xs : List Byte) (depth : Nat)
    (room : Room s depth) (nonempty : s.reg 6 ≠ 0) (head : byte s = b.setWidth 64) (small : b.toNat < 128) :
    ∃ out, RunWith (Allowed s (b::xs) depth) (env base) (entered base s) out ∧ Result s out (b::xs) depth := by
  have bnat : (byte s).toNat = b.toNat := by rw [head]; exact BitVec.toNat_setWidth_of_le (by decide)
  have at48 : (prepared base s).rip = base+48 := by rw [prepared_rip,bnat,ite_eq_left small]
  have initial := (prepared_tail base s b xs depth nonempty).trans
    ((terminal_run base (prepared base s) at48).map (allow_quiet s (b::xs) depth))
  have slots : [(tested base s).reg 4+16,(tested base s).reg 4+24] = [s.reg 4-8,s.reg 4] := by
    rw [tested_r4]; exact exit_slots _
  have keeps : Keeps s (tested base s) := (prepared_keeps base s).trans (terminal_keeps base (prepared base s))
  by_cases inside : b.toNat < (s.reg 2).toNat
  · have at61 : (tested base s).rip = base+61 := by rw [tested_rip,bnat,ite_eq_left inside]
    have after := success_run base (tested base s) at61
    rw [slots] at after
    refine ⟨success base (tested base s),initial.trans (after.map (allow_end s (b::xs) depth room)),?_⟩
    apply finish_result s (tested base s) _ (b::xs) depth (success_exit base (tested base s)) (tested_r4 base s)
      (by rw [tested_mem]; exact saved_word s) (by rw [tested_mem]; exact saved_return s)
      keeps (by rw [tested_mem]; exact saved_frame s depth room)
    simp only [List.map_cons,RuntimeLeb128.unsigned,RuntimeLeb128.ltb,Bool.cond_eq_ite,
      decide_eq_true_eq,small,inside,↓reduceIte,Answer,success_r0,success_r2,success_r1,tested_r3,bnat]
    decide
  · have at53 : (tested base s).rip = base+53 := by rw [tested_rip,bnat,ite_eq_right inside]
    have after := reject53_run base (tested base s) at53
    rw [slots] at after
    refine ⟨zero base (tested base s),initial.trans (after.map (allow_end s (b::xs) depth room)),?_⟩
    apply finish_result s (tested base s) _ (b::xs) depth (zero_exit base (tested base s)) (tested_r4 base s)
      (by rw [tested_mem]; exact saved_word s) (by rw [tested_mem]; exact saved_return s)
      keeps (by rw [tested_mem]; exact saved_frame s depth room)
    simp only [List.map_cons,RuntimeLeb128.unsigned,RuntimeLeb128.ltb,Bool.cond_eq_ite,
      decide_eq_true_eq,small,inside,↓reduceIte,Answer,zero_r0]

private theorem exhausted_result (base : W) (s : State) (b : Byte) (xs : List Byte) (depth : Nat)
    (room : Room s depth) (nonempty : s.reg 6 ≠ 0) (head : byte s = b.setWidth 64)
    (large : ¬ b.toNat < 128) (exhausted : ¬128 < (s.reg 2).toNat) :
    ∃ out, RunWith (Allowed s (b::xs) depth) (env base) (entered base s) out ∧ Result s out (b::xs) depth := by
  have bnat : (byte s).toNat = b.toNat := by rw [head]; exact BitVec.toNat_setWidth_of_le (by decide)
  have at80 : (prepared base s).rip = base+80 := by rw [prepared_rip,bnat,ite_eq_right large]
  have initial := (prepared_tail base s b xs depth nonempty).trans
    ((bounded_run base (prepared base s) at80).map (allow_quiet s (b::xs) depth))
  have slots : [(boundedInput base s).reg 4+16,(boundedInput base s).reg 4+24] = [s.reg 4-8,s.reg 4] := by
    rw [boundedInput_r4]; exact exit_slots _
  have at89 : (boundedInput base s).rip = base+89 := by rw [boundedInput_rip,ite_eq_right exhausted]
  have after := reject89_run base (boundedInput base s) at89
  rw [slots] at after
  refine ⟨zero base (boundedInput base s),initial.trans (after.map (allow_end s (b::xs) depth room)),?_⟩
  apply finish_result s (boundedInput base s) _ (b::xs) depth (zero_exit base (boundedInput base s)) (boundedInput_r4 base s)
    (by rw [boundedInput_mem]; exact saved_word s) (by rw [boundedInput_mem]; exact saved_return s)
    ((prepared_keeps base s).trans (bounded_keeps base (prepared base s)))
    (by rw [boundedInput_mem]; exact saved_frame s depth room)
  simp only [List.map_cons,RuntimeLeb128.unsigned,RuntimeLeb128.ltb,Bool.cond_eq_ite,
    decide_eq_true_eq,large,exhausted,↓reduceIte,Answer,zero_r0]

private theorem combine_value (x y : W) (small : x.toNat < 2^25)
    (lower : 128 ≤ y.toNat) (upper : y.toNat < 256) :
    (W.ext ((x <<< 7)+(y-128)) 0 32).toNat = y.toNat-128+128*x.toNat := by
  simp only [W.ext,BitVec.toNat_ofNat,Nat.shiftRight_zero,BitVec.toNat_add,
    BitVec.toNat_shiftLeft,BitVec.toNat_sub,Nat.shiftLeft_eq]
  change (((x.toNat*128 % 2^64+(2^64-128+y.toNat)%2^64)%2^64)%2^32)%2^64 = _
  omega

private theorem recursive_result (base : W) (s out : State) (b : Byte) (xs : List Byte) (depth : Nat)
    (room : Room s (depth+1)) (length : (s.reg 6).toNat = (b::xs).length)
    (bound : (s.reg 2).toNat ≤ 2^32) (head : byte s = b.setWidth 64)
    (large : ¬ b.toNat < 128) (more : 128 < (s.reg 2).toNat)
    (childRun : RunWith (Allowed (child base s) xs depth) (env base) (entered base (child base s)) out)
    (result : Result (child base s) out xs depth) :
    ∃ final, RunWith (Allowed s (b::xs) (depth+1)) (env base) (entered base s) final ∧ Result s final (b::xs) (depth+1) := by
  have bnat : (byte s).toNat = b.toNat := by rw [head]; exact BitVec.toNat_setWidth_of_le (by decide)
  have nonempty : s.reg 6 ≠ 0 := by intro z; rw [z] at length; change 0 = xs.length+1 at length; omega
  have at80 : (prepared base s).rip = base+80 := by rw [prepared_rip,bnat,ite_eq_right large]
  have at97 : (boundedInput base s).rip = base+97 := by rw [boundedInput_rip,ite_eq_left more]
  have initial := (prepared_tail base s b xs (depth+1) nonempty).trans
    ((bounded_run base (prepared base s) at80).map (allow_quiet s (b::xs) (depth+1)))
  have ran := (initial.trans (recursive_entry base s b xs depth room at97)).trans
    (childRun.map (allow_child base s b xs depth room))
  have backpc : out.rip = base+109 := by
    rw [result.2.2.2.1,child_mem,child_r4,childMem,ProcessorRun.word_write]
  have backsp : out.reg 4 = s.reg 4-24 := by rw [result.2.2.1,child_r4]; exact return_slot _
  have after1 := resume_run base out backpc
  have pre := ran.trans (after1.map (allow_quiet s (b::xs) (depth+1)))
  have memory := child_parent_frame base s out xs depth room result
  have keeps := (child_keeps base s).trans (result_keeps _ _ _ _ result)
  have rkeeps := keeps.trans (resumed_keeps base out)
  have rsp : (resumed base out).reg 4 = s.reg 4-24 := (resumed_r4 base out).trans backsp
  have childAnswer := result.1
  rw [child_bound] at childAnswer
  have specification : RuntimeLeb128.unsigned (s.reg 2).toNat ((b::xs).map BitVec.toNat) =
      RuntimeLeb128.extend b.toNat (RuntimeLeb128.unsigned ((s.reg 2).toNat/128) (xs.map BitVec.toNat)) := by
    simp only [List.map_cons,RuntimeLeb128.unsigned,RuntimeLeb128.ltb,Bool.cond_eq_ite,
      decide_eq_true_eq,large,more,↓reduceIte]
  cases answer : RuntimeLeb128.unsigned ((s.reg 2).toNat/128) (xs.map BitVec.toNat) with
  | none =>
    rw [answer] at childAnswer
    have tag : out.reg 0 = 0 := childAnswer
    have at123 : (resumed base out).rip = base+123 := by rw [resumed_rip,tag]; rfl
    have after := reject123_run base (resumed base out) at123
    have slots : [(resumed base out).reg 4+16,(resumed base out).reg 4+24] = [s.reg 4-8,s.reg 4] := by
      rw [rsp]; exact exit_slots _
    rw [slots] at after
    refine ⟨zero base (resumed base out),pre.trans (after.map (allow_end s (b::xs) (depth+1) room)),?_⟩
    apply finish_result s (resumed base out) _ (b::xs) (depth+1) (zero_exit base (resumed base out)) rsp
      (by rw [resumed_mem]; exact memory.2.1) (by rw [resumed_mem]; exact memory.2.2)
      rkeeps (by rw [resumed_mem]; exact memory.1)
    rw [specification,answer]
    exact zero_r0 base (resumed base out)
  | some val =>
    obtain ⟨v,k⟩ := val
    rw [answer] at childAnswer
    obtain ⟨tag,value,width⟩ := childAnswer
    have math := fits ((s.reg 2).toNat/128) xs
    rw [answer] at math
    change v < (s.reg 2).toNat/128 ∧ 0 < k ∧ k ≤ xs.length at math
    have at157 : (resumed base out).rip = base+157 := by rw [resumed_rip,tag]; rfl
    have after2 := combine_run base (resumed base out) at157
    have after3 := finish_run base (combined base (resumed base out)) (combined_rip base _)
    have csp : (combined base (resumed base out)).reg 4 = s.reg 4-24 := (combined_r4 base _).trans rsp
    have slots : [(combined base (resumed base out)).reg 4+16,(combined base (resumed base out)).reg 4+24] = [s.reg 4-8,s.reg 4] := by
      rw [csp]; exact exit_slots _
    rw [slots] at after3
    refine ⟨finish base (combined base (resumed base out)),
      (pre.trans (after2.map (allow_quiet s (b::xs) (depth+1)))).trans
        (after3.map (allow_end s (b::xs) (depth+1) room)),?_⟩
    apply finish_result s (combined base (resumed base out)) _ (b::xs) (depth+1)
      (finish_exit base _) csp
      (by rw [combined_mem,resumed_mem]; exact memory.2.1)
      (by rw [combined_mem,resumed_mem]; exact memory.2.2)
      (rkeeps.trans (combined_keeps base _))
      (by rw [combined_mem,resumed_mem]; exact memory.1)
    rw [specification,answer]
    change _ = 1 ∧ _ = b.toNat-128+128*v ∧ _ = k+1
    refine ⟨finish_r0 base _,?_,?_⟩
    · rw [finish_r2,combined_r2,resumed_r1,resumed_r3,result.2.1,child_r3]
      rw [combine_value (out.reg 2) (byte s) (by rw [value]; omega) (by rw [bnat]; omega) (by rw [bnat]; exact b.isLt),bnat,value]
    · rw [finish_r1,combined_r6,resumed_r6,BitVec.toNat_add,width]
      have size := (s.reg 6).isLt
      simp only [List.length_cons] at length
      change (k+1)%2^64 = k+1
      omega

theorem exists_body (base : W) (s : State) (xs : List Byte) (depth : Nat)
    (length : (s.reg 6).toNat = xs.length) (bound : (s.reg 2).toNat ≤ 2^32)
    (bits : (s.reg 2).toNat ≤ 128^(depth+1)) (room : Room s depth)
    (sep : Separate s xs depth) (bytes : Bytes s.mem (s.reg 7) xs) :
    ∃ out, RunWith (Allowed s xs depth) (env base) (entered base s) out ∧ Result s out xs depth := by
  induction depth using Nat.strongRecOn generalizing s xs with
  | ind depth ih =>
    cases xs with
    | nil => exact empty_result base s depth length room
    | cons b xs =>
      have nonempty : s.reg 6 ≠ 0 := by intro z; rw [z] at length; change 0 = xs.length+1 at length; omega
      have head := saved_byte s b xs depth room sep bytes
      by_cases small : b.toNat < 128
      · exact terminal_result base s b xs depth room nonempty head small
      by_cases more : 128 < (s.reg 2).toNat
      · have positive : 0 < depth := by
          by_cases zero : depth = 0
          · rw [zero] at bits
            change (s.reg 2).toNat ≤ 128 at bits
            omega
          · omega
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
        have cr := (child_room base s k room).1
        have cb := child_bytes base s b xs k room sep bytes
        have cbound : ((child base s).reg 2).toNat ≤ 2^32 := by rw [child_bound]; omega
        have cbits : ((child base s).reg 2).toNat ≤ 128^(k+1) := by
          rw [child_bound]
          rw [Nat.pow_succ] at bits
          omega
        obtain ⟨out,ran,result⟩ := ih k (by omega) (child base s) xs (child_length base s b xs length)
          cbound cbits cr cb.1 cb.2
        exact recursive_result base s out b xs k room length bound head small more ran result
      · exact exhausted_result base s b xs depth room nonempty head small more

theorem exists_run (base : W) (s : State) (xs : List Byte) (depth : Nat)
    (pc : s.rip = base) (length : (s.reg 6).toNat = xs.length) (bound : (s.reg 2).toNat ≤ 2^32)
    (bits : (s.reg 2).toNat ≤ 128^(depth+1)) (room : Room s depth)
    (sep : Separate s xs depth) (bytes : Bytes s.mem (s.reg 7) xs) :
    ∃ out, RunWith (Allowed s xs depth) (env base) s out ∧ Result s out xs depth := by
  obtain ⟨out,ran,result⟩ := exists_body base s xs depth length bound bits room sep bytes
  exact ⟨out,((enter_run base s pc (room_entry s depth room)).map (allow_enter s xs depth room)).trans ran,result⟩

#print axioms exists_run

def CodeSeparate (base : W) (s : State) (depth : Nat) : Prop :=
  ∀ i < bs.length, (base+BitVec.ofNat 64 i).toNat < low s depth ∨
    (s.reg 4).toNat ≤ (base+BitVec.ofNat 64 i).toNat

theorem stores_miss (base : W) (s : State) (xs : List Byte) (depth : Nat) (room : Room s depth)
    (code : CodeSeparate base s depth) (e : Event) (h : Allowed s xs depth e) :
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

theorem result (base : W) (s : State) (xs : List Byte) (depth : Nat) (u : Nat → Loc → W)
    (loaded : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base)
    (length : (s.reg 6).toNat = xs.length) (bound : (s.reg 2).toNat ≤ 2^32)
    (bits : (s.reg 2).toNat ≤ 128^(depth+1)) (room : Room s depth)
    (sep : Separate s xs depth) (bytes : Bytes s.mem (s.reg 7) xs) (code : CodeSeparate base s depth) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      Result s out xs depth ∧ ∀ e ∈ es, Allowed s xs depth e ∧ (ProcessorRun.image bs).Runs base e := by
  obtain ⟨out,ran,answer⟩ := exists_run base s xs depth pc length bound bits room sep bytes
  obtain ⟨n,es,run,events⟩ := ran u
  exact ⟨n,out,es,ProcessorRun.run_loaded bs base Observer.standard n u s out es loaded run
      (fun e he => stores_miss base s xs depth room code e (events e he)),answer,
    fun e he => ⟨events e he,ProcessorRun.run_inside bs base Observer.standard n u s out es run e he⟩⟩

def U32Result (s out : State) (xs : List Byte) : Prop :=
  Answer out (RuntimeLeb128.u32_prefix (xs.map BitVec.toNat)) ∧
  out.reg 3 = s.reg 3 ∧ out.reg 4 = s.reg 4+8 ∧ out.rip = s.mem.word (s.reg 4) 8 0 ∧
  (∀ l, l ∉ [0,1,2,4,6,7,16,17,18,19] → out.reg l = s.reg l) ∧
  StackMemory.Frame ((s.reg 4).toNat+8-160) (s.reg 4).toNat s.mem out.mem

theorem u32_result (base : W) (s : State) (xs : List Byte) (u : Nat → Loc → W)
    (loaded : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base)
    (length : (s.reg 6).toNat = xs.length) (bound : s.reg 2 = 2^32)
    (room : Room s 4) (sep : Separate s xs 4) (bytes : Bytes s.mem (s.reg 7) xs)
    (code : CodeSeparate base s 4) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      U32Result s out xs ∧ ∀ e ∈ es, Allowed s xs 4 e ∧ (ProcessorRun.image bs).Runs base e := by
  have b : (s.reg 2).toNat = 2^32 := by rw [bound]; rfl
  obtain ⟨n,out,es,ran,answer,safe⟩ := result base s xs 4 u loaded pc length
    (by rw [b]; exact Nat.le_refl _) (by rw [b]; decide) room sep bytes code
  refine ⟨n,out,es,ran,?_,safe⟩
  simpa only [Result,U32Result,RuntimeLeb128.u32_prefix,b,low] using answer

theorem input_preserved (s out : State) (xs : List Byte) (depth : Nat)
    (sep : Separate s xs depth) (bytes : Bytes s.mem (s.reg 7) xs) (result : Result s out xs depth) :
    Bytes out.mem (s.reg 7) xs :=
  ProcessorDecoder.bytes_frame s.mem out.mem (s.reg 7) xs (low s depth) (s.reg 4).toNat result.2.2.2.2.2 sep bytes

#print axioms result
#print axioms u32_result
#print axioms input_preserved

end ProcessorLeb128
