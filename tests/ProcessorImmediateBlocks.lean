-- SPDX-License-Identifier: Apache-2.0
import ProcessorImmediateMachine
open Isa Isa.Core
open ProcessorRun (move compareState RunWith)
open ProcessorDecoder
namespace ProcessorImmediate
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
attribute [local irreducible] Mem.word Mem.write

def entered (base : W) (s : State) : State :=
  {reg := setAll s.reg [(7,pointer s),(6,length s),(2,2^32),(4,s.reg 4-8)],
   mem := s.mem.write (s.reg 4-8) 8 [base+25], rip := target base}

def EntryAccess (s : State) (e : Event) : Prop :=
  (e.isStore = false ∧ e.size = 0) ∨
  (e.isStore = false ∧ e.size = 8 ∧ e.addr ∈ [s.reg 4+72,s.reg 4+80]) ∨
  (e.isStore = true ∧ e.size = 8 ∧ e.addr = s.reg 4-8)

theorem enter_run (base : W) (s : State) (pc : s.rip = base) :
    RunWith (EntryAccess s) (env base) s (entered base s) := by
  apply RunWith.trans (RunWith.one (fun u => step0 base s u (by simpa using pc)) (by simp [EntryAccess]))
  apply RunWith.trans (RunWith.one (fun u => step5 base _ u rfl) (by simp [EntryAccess,move]))
  apply RunWith.trans (RunWith.one (fun u => step10 base _ u rfl) (by simp [EntryAccess]))
  apply RunWith.one
  · intro u
    simpa [entered,pushState,move,setAll,pointer,length] using step20 base
      (move (move (move s (base+5) 7 (pointer s)) (base+10) 6 (length s)) (base+20) 2 (2^32)) u rfl
  · simp [EntryAccess]

def checked (base : W) (s : State) : State :=
  let t := move (move s (base+28) 10 (s.reg 0)) (base+31) 9 (s.reg 2)
  let t := compareState t (base+35) 32 (W.ext (s.reg 0) 0 32) 1
  {t with rip := if W.ext (W.ext (s.reg 0) 0 32-1) 0 32 = 0 then base+41 else base+2287}

def accepted (base : W) (s : State) : State :=
  let t := move s (base+44) 5 (W.ext (s.reg 9) 0 32)
  let t := compareState t (base+53) 8 (opcode s) 17
  {t with rip := if t.reg 17 = 0 then base+218 else base+59}

def ResumeAccess (s : State) (e : Event) : Prop :=
  e.isStore = false ∧ (e.size = 0 ∨ e.size = 1 ∧ e.addr = s.reg 4+168)

theorem check_run (base : W) (s : State) (pc : s.rip = base+25) :
    RunWith (ResumeAccess s) (env base) s (checked base s) := by
  apply RunWith.trans (RunWith.one (fun u => step25 base s u pc) (by simp [ResumeAccess]))
  apply RunWith.trans (RunWith.one (fun u => step28 base _ u rfl) (by simp [ResumeAccess]))
  apply RunWith.trans (RunWith.one (fun u => step31 base _ u rfl) (by simp [ResumeAccess]))
  apply RunWith.one
  · intro u
    simpa [checked,compareState,move,setAll,W.ofBool] using step35 base
      (compareState (move (move s (base+28) 10 (s.reg 0)) (base+31) 9 (s.reg 2))
        (base+35) 32 (W.ext (s.reg 0) 0 32) 1) u rfl
  · simp [ResumeAccess]

theorem accept_run (base : W) (s : State) (pc : s.rip = base+41) :
    RunWith (ResumeAccess s) (env base) s (accepted base s) := by
  apply RunWith.trans (RunWith.one (fun u => step41 base s u pc) (by simp [ResumeAccess]))
  apply RunWith.trans (RunWith.one (fun u => step44 base _ u rfl) (by simp [ResumeAccess,move]))
  apply RunWith.one
  · intro u
    simpa only [accepted,opcode,move,setAll,Nat.reduceEqDiff,↓reduceIte] using step53 base
      (compareState (move s (base+44) 5 (W.ext (s.reg 9) 0 32)) (base+53) 8 (opcode s) 17) u rfl
  · simp [ResumeAccess]

@[simp] theorem checked_mem (base : W) (s : State) : (checked base s).mem = s.mem := rfl
@[simp] theorem checked_sp (base : W) (s : State) : (checked base s).reg 4 = s.reg 4 := rfl
@[simp] theorem accepted_mem (base : W) (s : State) : (accepted base s).mem = s.mem := rfl
@[simp] theorem accepted_sp (base : W) (s : State) : (accepted base s).reg 4 = s.reg 4 := rfl

theorem opcode_eq (s : State) : W.ext (opcode s-17) 0 8 = 0 ↔ s.mem (s.reg 4+168) = 17 := by
  constructor
  · intro eq
    have nat := congrArg BitVec.toNat eq
    have bound := (s.mem (s.reg 4+168)).isLt
    simp only [W.ext,opcode,BitVec.toNat_ofNat,BitVec.toNat_sub,BitVec.toNat_setWidth,Nat.shiftRight_zero] at nat
    apply BitVec.eq_of_toNat_eq
    change _ = 17
    change ((2^64-17+(s.mem (s.reg 4+168)).toNat % 2^64)%2^64%256)%2^64 = 0 at nat
    omega
  · intro eq
    simp only [opcode,eq]
    rfl

end ProcessorImmediate
