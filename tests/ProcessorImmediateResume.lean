-- SPDX-License-Identifier: Apache-2.0
import ProcessorImmediateState
open Isa Isa.Core ProcessorDecoder
open ProcessorRun (RunWith move compareState)
namespace ProcessorImmediate
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write

def Keeps (s out : State) : Prop :=
  ∀ l, l ∉ [0,1,2,4,5,6,7,9,10,16,17,18,19] → out.reg l = s.reg l

def Result (base : W) (s out : State) (xs : List Byte) : Prop :=
  (match RuntimeLeb128.u32_prefix (xs.map BitVec.toNat) with
   | none => out.rip = base+2287 ∧ out.reg 0 = 0 ∧ out.reg 10 = 0
   | some (v,k) => out.rip = (if s.mem (s.reg 4+168) = 17 then base+59 else base+218) ∧
       out.reg 0 = 1 ∧ out.reg 10 = 1 ∧ (out.reg 2).toNat = v ∧ (out.reg 9).toNat = v ∧
       (out.reg 5).toNat = v ∧ (out.reg 1).toNat = k) ∧
  out.reg 3 = s.reg 3 ∧ out.reg 4 = s.reg 4 ∧ Keeps s out ∧
  StackMemory.Frame ((s.reg 4).toNat-160) (s.reg 4).toNat s.mem out.mem

theorem checked_keeps (base : W) (s : State) : Keeps s (checked base s) := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl
  simp [checked,compareState,move,setAll,hl]

theorem accepted_keeps (base : W) (s : State) : Keeps s (accepted base s) := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl
  simp [accepted,compareState,move,setAll,hl]

theorem returned_keeps (base : W) (s out : State) (xs : List Byte)
    (answer : ProcessorLeb128.U32Result (entered base s) out xs) : Keeps s out := by
  intro l hl
  have small : l ∉ [0,1,2,4,6,7,16,17,18,19] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl ⊢
    exact ⟨hl.1,hl.2.1,hl.2.2.1,hl.2.2.2.1,hl.2.2.2.2.2.1,hl.2.2.2.2.2.2.1,
      hl.2.2.2.2.2.2.2.2.2⟩
  rw [answer.2.2.2.2.1 l small]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl
  simp [entered,setAll,hl]

theorem Keeps.trans {s mid out : State} (h : Keeps s mid) (g : Keeps mid out) : Keeps s out :=
  fun l hl => (g l hl).trans (h l hl)

theorem checked_pc (base : W) (s : State) (tag : s.reg 0 = 1) : (checked base s).rip = base+41 := by
  simp [checked,tag,W.ext]

theorem checked_register (base : W) (s : State) (l : Loc)
    (hl : l ∉ [9,10,16,17,18,19]) : (checked base s).reg l = s.reg l := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl
  simp [checked,compareState,move,setAll,hl]

theorem accepted_register (base : W) (s : State) (l : Loc)
    (hl : l ∉ [5,16,17,18,19]) : (accepted base s).reg l = s.reg l := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl
  simp [accepted,compareState,move,setAll,hl]

theorem accepted_pc (base : W) (s : State) :
    (accepted base s).rip = (if s.mem (s.reg 4+168) = 17 then base+59 else base+218) := by
  by_cases z : W.ext (opcode s-17) 0 8 = 0
  · have eq := (opcode_eq s).mp z
    simp only [accepted,compareState,setAll,Nat.reduceEqDiff,↓reduceIte,W.ofBool,decide_eq_true_eq,z,eq]
    rfl
  · have neq : s.mem (s.reg 4+168) ≠ 17 := fun h => z ((opcode_eq s).mpr h)
    simp only [accepted,compareState,setAll,Nat.reduceEqDiff,↓reduceIte,W.ofBool,decide_eq_true_eq,z,neq]

theorem resume (base : W) (s mid : State) (xs : List Byte) (room : Room s)
    (answer : ProcessorLeb128.U32Result (entered base s) mid xs) :
    ∃ out, RunWith (ResumeAccess s) (env base) mid out ∧ Result base s out xs := by
  have ran := (check_run base mid (returned_pc base s mid xs answer)).map (fun e h => by
    simpa only [ResumeAccess,returned_sp base s mid xs answer] using h)
  have frame := returned_frame base s mid xs room answer
  have kept := returned_keeps base s mid xs answer
  have pc := returned_opcode base s mid xs room answer
  have sp := returned_sp base s mid xs answer
  have rb : mid.reg 3 = s.reg 3 := answer.2.1
  have value := answer.1
  cases decoded : RuntimeLeb128.u32_prefix (xs.map BitVec.toNat) with
  | none =>
    rw [decoded] at value
    change mid.reg 0 = 0 at value
    refine ⟨checked base mid,ran,?_,?_,?_,?_,?_⟩
    · simp [decoded,checked,move,compareState,setAll,value,W.ext]
    · exact (checked_register base mid 3 (by decide)).trans rb
    · exact (checked_sp base mid).trans sp
    · exact kept.trans (checked_keeps base mid)
    · exact frame
  | some val =>
    obtain ⟨v,k⟩ := val
    rw [decoded] at value
    obtain ⟨tag,val,width⟩ := value
    have after := (accept_run base (checked base mid) (checked_pc base mid tag)).map (fun e h => by
      simpa only [ResumeAccess,checked_sp,sp] using h)
    refine ⟨accepted base (checked base mid),ran.trans after,?_,?_,?_,?_,?_⟩
    · change (match RuntimeLeb128.u32_prefix (xs.map BitVec.toNat) with | none => _ | some (v,k) => _) 
      rw [decoded]
      refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
      · rw [accepted_pc]
        simp only [checked_mem,checked_sp,pc]
      · simpa only [accepted_register base _ 0 (by decide),checked_register base _ 0 (by decide)] using tag
      · simpa [accepted,checked,move,compareState,setAll] using tag
      · simpa only [accepted_register base _ 2 (by decide),checked_register base _ 2 (by decide)] using val
      · simpa [accepted,checked,move,compareState,setAll] using val
      · have fits := ProcessorLeb128.fits (2^32) xs
        change (match RuntimeLeb128.u32_prefix (xs.map BitVec.toNat) with | none => _ | some (v,k) => _) at fits
        rw [decoded] at fits
        have small : v < 2^32 := fits.1
        change (W.ext (mid.reg 2) 0 32).toNat = v
        simp only [W.ext,BitVec.toNat_ofNat,Nat.shiftRight_zero,val]
        omega
      · simpa only [accepted_register base _ 1 (by decide),checked_register base _ 1 (by decide)] using width
    · exact (accepted_register base _ 3 (by decide)).trans ((checked_register base mid 3 (by decide)).trans rb)
    · exact (accepted_sp base _).trans ((checked_sp base mid).trans sp)
    · exact (kept.trans (checked_keeps base mid)).trans (accepted_keeps base _)
    · exact frame

end ProcessorImmediate
