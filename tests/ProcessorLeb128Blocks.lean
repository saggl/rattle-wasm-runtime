-- SPDX-License-Identifier: Apache-2.0
import ProcessorLeb128Machine
open Isa Isa.Core
open ProcessorRun (RunWith move compareState)
open ProcessorDecoder (Effects saved reserved checked entered StackRoom advance zero
  pushState popState arithmetic testState)
namespace ProcessorLeb128
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] Mem.word Mem.write

theorem enter_run (base : W) (s : State) (pc : s.rip = base) (room : StackRoom s) :
    RunWith (Effects [s.reg 4-8] [] []) (env base) s (entered base s) := by
  have sub : s.reg 4-8-16 = s.reg 4-24 := by bv_omega
  have cc : (checked base s).reg 18 = (checked base s).reg 19 := by
    apply BitVec.xor_eq_zero_iff.mp
    change W.ext (s.reg 4-24-s.reg 15) 63 1 ^^^ Op.eval (.ovfSub 64) (s.reg 4-24) (s.reg 15) 0 = 0
    have val : (s.reg 4-24).toNat = (s.reg 4).toNat-24 := by
      rw [BitVec.toNat_sub]
      change (2^64-24+(s.reg 4).toNat)%2^64 = (s.reg 4).toNat-24
      have := (s.reg 4).isLt; have := room.1; omega
    apply ProcessorRun.comparison_safe
    · rw [val]; have := room.2.1; omega
    · rw [val]; exact room.2.2
  apply RunWith.trans (RunWith.one (fun u => step0 base s u (by simpa using pc)) (by simp [Effects]))
  apply RunWith.trans (RunWith.one (fun u => step1 base (saved base s) u rfl) (by simp [Effects]))
  have next : arithmetic (saved base s) (base+5) 4 ((saved base s).reg 4) 16 true = reserved base s := rfl
  rw [next]
  have cmp (u) : step (env base) u (reserved base s) = some (checked base s,⟨base+5,0,0,false,[]⟩) := by
    simpa only [checked,reserved,saved,pushState,arithmetic,setAll,Nat.reduceEqDiff,↓reduceIte,sub] using step5 base (reserved base s) u rfl
  apply RunWith.trans (RunWith.one cmp (by simp [Effects]))
  have branch (u) : step (env base) u (checked base s) = some ({checked base s with rip := base+14},⟨base+8,0,0,false,[]⟩) := by
    simpa only [show (checked base s).rip = base+8 from rfl,cc,ne_eq,not_true_eq_false,↓reduceIte] using step8 base (checked base s) u rfl
  apply RunWith.trans (RunWith.one branch (by simp [Effects]))
  apply RunWith.trans (RunWith.one (fun u => step14 base _ u rfl) (by simp [Effects]))
  apply RunWith.one (e := ⟨base+17,0,0,false,[]⟩)
  · intro u
    by_cases zero : s.reg 6 = 0 <;> simpa [zero,entered,testState,checked,reserved,saved,pushState,arithmetic,compareState,setAll,
      Nat.reduceEqDiff,↓reduceIte,W.ofBool,ite_not] using step17 base (testState {checked base s with rip := base+14} (base+17)) u rfl
  · simp [Effects]

theorem advance_run (base : W) (s : State) (pc : s.rip = base+19) :
    RunWith (Effects [] [] []) (env base) s (advance base s) := by
  apply RunWith.trans (RunWith.one (fun u => step19 base _ u pc) (by
    simp [Effects]))
  apply RunWith.trans (RunWith.one (fun u => step23 base _ u rfl) (by
    simp [Effects]))
  exact RunWith.one (fun u => step27 base _ u rfl) (by
    simp [Effects])

theorem zero_run (base : W) (s : State) (pc : s.rip = base+29) :
    RunWith (Effects [] [] [s.reg 4+16,s.reg 4+24]) (env base) s (zero base s) := by
  apply RunWith.trans (RunWith.one (fun u => step29 base _ u pc) (by
    simp [Effects]))
  apply RunWith.trans (RunWith.one (fun u => step31 base _ u rfl) (by
    simp [Effects]))
  apply RunWith.trans (RunWith.one (fun u => step35 base _ u rfl) (by
    simp [Effects,arithmetic,ProcessorRun.zeroState,setAll]))
  exact RunWith.one (fun u => step36 base _ u rfl) (by
    simp [Effects,arithmetic,popState,ProcessorRun.zeroState,setAll,BitVec.add_assoc])

theorem reject53_run (base : W) (s : State) (pc : s.rip = base+53) :
    RunWith (Effects [] [] [s.reg 4+16,s.reg 4+24]) (env base) s (zero base s) := by
  apply RunWith.trans (RunWith.one (fun u => step53 base _ u pc) (by
    simp [Effects]))
  apply RunWith.trans (RunWith.one (fun u => step55 base _ u rfl) (by
    simp [Effects]))
  apply RunWith.trans (RunWith.one (fun u => step59 base _ u rfl) (by
    simp [Effects,arithmetic,ProcessorRun.zeroState,setAll]))
  exact RunWith.one (fun u => step60 base _ u rfl) (by
    simp [Effects,arithmetic,popState,ProcessorRun.zeroState,setAll,BitVec.add_assoc])

theorem reject89_run (base : W) (s : State) (pc : s.rip = base+89) :
    RunWith (Effects [] [] [s.reg 4+16,s.reg 4+24]) (env base) s (zero base s) := by
  apply RunWith.trans (RunWith.one (fun u => step89 base _ u pc) (by
    simp [Effects]))
  apply RunWith.trans (RunWith.one (fun u => step91 base _ u rfl) (by
    simp [Effects]))
  apply RunWith.trans (RunWith.one (fun u => step95 base _ u rfl) (by
    simp [Effects,arithmetic,ProcessorRun.zeroState,setAll]))
  exact RunWith.one (fun u => step96 base _ u rfl) (by
    simp [Effects,arithmetic,popState,ProcessorRun.zeroState,setAll,BitVec.add_assoc])

theorem reject123_run (base : W) (s : State) (pc : s.rip = base+123) :
    RunWith (Effects [] [] [s.reg 4+16,s.reg 4+24]) (env base) s (zero base s) := by
  apply RunWith.trans (RunWith.one (fun u => step123 base _ u pc) (by
    simp [Effects]))
  apply RunWith.trans (RunWith.one (fun u => step125 base _ u rfl) (by
    simp [Effects]))
  apply RunWith.trans (RunWith.one (fun u => step129 base _ u rfl) (by
    simp [Effects,arithmetic,ProcessorRun.zeroState,setAll]))
  exact RunWith.one (fun u => step130 base _ u rfl) (by
    simp [Effects,arithmetic,popState,ProcessorRun.zeroState,setAll,BitVec.add_assoc])

def selected (base : W) (s : State) : State :=
  let b := (s.mem (s.reg 7)).setWidth 64
  {compareState (move s (base+40) 3 b) (base+46) 32 (W.ext b 0 32) 128 with
    rip := if b.toNat < 128 then base+48 else base+80}

theorem select_run (base : W) (s : State) (pc : s.rip = base+37) :
    RunWith (Effects [] [s.reg 7] []) (env base) s (selected base s) := by
  apply RunWith.trans (RunWith.one (fun u => step37 base s u pc) (by simp [Effects]))
  apply RunWith.trans (RunWith.one (fun u => step40 base _ u rfl) (by simp [Effects]))
  apply RunWith.one (e := ⟨base+46,0,0,false,[]⟩)
  · intro u
    have bound := (s.mem (s.reg 7)).isLt
    have small32 : (s.mem (s.reg 7)).toNat < 2^32 := by omega
    have small64 : (s.mem (s.reg 7)).toNat < 2^64 := by omega
    by_cases small : (s.mem (s.reg 7)).toNat < 128 <;>
      simpa [selected,compareState,move,setAll,Op.eval,W.ofBool,W.ext,
        Nat.mod_eq_of_lt small32,Nat.mod_eq_of_lt small64,small] using step46 base
          (compareState (move s (base+40) 3 ((s.mem (s.reg 7)).setWidth 64)) (base+46) 32
            (W.ext ((s.mem (s.reg 7)).setWidth 64) 0 32) 128) u rfl
  · simp [Effects]

def terminal (base : W) (s : State) : State :=
  {compareState s (base+51) 64 (s.reg 3) (s.reg 2) with
    rip := if (s.reg 3).toNat < (s.reg 2).toNat then base+61 else base+53}

theorem terminal_run (base : W) (s : State) (pc : s.rip = base+48) :
    RunWith (Effects [] [] []) (env base) s (terminal base s) := by
  apply RunWith.trans (RunWith.one (fun u => step48 base s u pc) (by simp [Effects]))
  apply RunWith.one (e := ⟨base+51,0,0,false,[]⟩)
  · intro u
    by_cases small : (s.reg 3).toNat < (s.reg 2).toNat <;>
      simpa [terminal,compareState,setAll,Op.eval,W.ofBool,Nat.mod_eq_of_lt (s.reg 3).isLt,
        Nat.mod_eq_of_lt (s.reg 2).isLt,small] using step51 base
          (compareState s (base+51) 64 (s.reg 3) (s.reg 2)) u rfl
  · simp [Effects]

def bounded (base : W) (s : State) : State :=
  {compareState s (base+87) 64 (s.reg 2) 128 with
    rip := if 128 < (s.reg 2).toNat then base+97 else base+89}

theorem bounded_run (base : W) (s : State) (pc : s.rip = base+80) :
    RunWith (Effects [] [] []) (env base) s (bounded base s) := by
  apply RunWith.trans (RunWith.one (fun u => step80 base s u pc) (by simp [Effects]))
  apply RunWith.one (e := ⟨base+87,0,0,false,[]⟩)
  · intro u
    have or_zero (x y : W) : x ||| y = 0 ↔ x = 0 ∧ y = 0 := BitVec.or_eq_zero_iff
    have bool_zero (b : Bool) : W.ofBool b = 0 ↔ b = false := by cases b <;> decide
    have ext64 (v : W) : W.ext v 0 64 = v := by simp [W.ext,Nat.mod_eq_of_lt v.isLt]
    have subzero : s.reg 2-128 = 0 ↔ (s.reg 2).toNat = 128 := by bv_omega
    have cc : (compareState s (base+87) 64 (s.reg 2) 128).reg 16 |||
        (compareState s (base+87) 64 (s.reg 2) 128).reg 17 = 0 ↔ 128 < (s.reg 2).toNat := by
      change Op.eval (.borrow 64) (s.reg 2) 128 0 ||| W.ofBool (W.ext (s.reg 2-128) 0 64 = 0) = 0 ↔ _
      rw [or_zero,ext64]
      simp only [Op.eval,bool_zero,decide_eq_false_iff_not,subzero]
      have small := (s.reg 2).isLt
      simp only [Nat.mod_eq_of_lt small]
      change (¬(s.reg 2).toNat < 128) ∧ ¬(s.reg 2).toNat = 128 ↔ _
      omega
    simpa only [bounded,cc,show (compareState s (base+87) 64 (s.reg 2) 128).rip = base+87 from rfl] using step87 base (compareState s (base+87) 64 (s.reg 2) 128) u rfl
  · simp [Effects]

def success (base : W) (s : State) : State :=
  let s := move s (base+66) 0 1
  let s := move s (base+69) 2 (s.reg 3)
  let s := move s (base+74) 1 1
  let s := arithmetic s (base+78) 4 (s.reg 4) 16 false
  let s := popState s (base+79)
  ProcessorRun.retState s

theorem success_run (base : W) (s : State) (pc : s.rip = base+61) :
    RunWith (Effects [] [] [s.reg 4+16,s.reg 4+24]) (env base) s (success base s) := by
  apply RunWith.trans (RunWith.one (fun u => step61 base _ u pc) (by
    simp [Effects]))
  apply RunWith.trans (RunWith.one (fun u => step66 base _ u rfl) (by
    simp [Effects]))
  apply RunWith.trans (RunWith.one (fun u => step69 base _ u rfl) (by
    simp [Effects]))
  apply RunWith.trans (RunWith.one (fun u => step74 base _ u rfl) (by
    simp [Effects]))
  apply RunWith.trans (RunWith.one (fun u => step78 base _ u rfl) (by
    simp [Effects,move,arithmetic,setAll]))
  exact RunWith.one (fun u => step79 base _ u rfl) (by
    simp [Effects,move,arithmetic,popState,setAll,BitVec.add_assoc])

def finish (base : W) (s : State) : State :=
  let s := move s (base+146) 1 (s.reg 6+1)
  let s := move s (base+151) 0 1
  let s := arithmetic s (base+155) 4 (s.reg 4) 16 false
  let s := popState s (base+156)
  ProcessorRun.retState s

theorem finish_run (base : W) (s : State) (pc : s.rip = base+142) :
    RunWith (Effects [] [] [s.reg 4+16,s.reg 4+24]) (env base) s (finish base s) := by
  apply RunWith.trans (RunWith.one (fun u => step142 base _ u pc) (by
    simp [Effects]))
  apply RunWith.trans (RunWith.one (fun u => step146 base _ u rfl) (by
    simp [Effects]))
  apply RunWith.trans (RunWith.one (fun u => step151 base _ u rfl) (by
    simp [Effects]))
  apply RunWith.trans (RunWith.one (fun u => step155 base _ u rfl) (by
    simp [Effects,move,arithmetic,setAll]))
  exact RunWith.one (fun u => step156 base _ u rfl) (by
    simp [Effects,move,arithmetic,popState,setAll,BitVec.add_assoc])

-- SHR's overflow flag is arbitrary. The callee's stack subtraction overwrites it.
def callState (base : W) (s : State) (overflow : W) : State :=
  let s := shrState s (base+101) overflow
  let s := move s (base+104) 7 (s.reg 1)
  pushState s base (base+109)

theorem entered_call (base : W) (s : State) (overflow : W) :
    entered base (callState base s overflow) = entered base (callState base s 0) := by
  simp only [entered,checked,reserved,saved,callState,shrState,move,pushState,arithmetic,
    compareState,testState,setAll,Nat.reduceEqDiff,↓reduceIte]
  congr 1
  funext l
  by_cases h : l = 19 <;> simp [h]

theorem recurse_enter_run (base : W) (s : State) (pc : s.rip = base+97)
    (room : StackRoom (callState base s 0)) :
    RunWith (Effects [s.reg 4-8,s.reg 4-16] [] []) (env base) s
      (entered base (callState base s 0)) := by
  intro u
  let a := shrState s (base+101) (u 0 19)
  let b := move a (base+104) 7 (a.reg 1)
  let c := callState base s (u 0 19)
  have ranHead : run (env base) 3 u s = some (c,
      [⟨s.rip,0,0,false,[]⟩,⟨base+101,0,0,false,[]⟩,⟨base+104,s.reg 4-8,8,true,[]⟩]) := by
    have h0 := step97 base s (u 0) pc
    have h1 := step101 base a (u 1) rfl
    have h2 := step104 base b (u 2) rfl
    dsimp only [a,b] at h1 h2
    simp only [run,Nat.reduceAdd,h0,h1,h2]
    rfl
  have room' : StackRoom c := by
    simpa only [c,callState,StackRoom,shrState,move,pushState,setAll,Nat.reduceEqDiff,↓reduceIte] using room
  obtain ⟨n,es,ran,events⟩ := enter_run base c rfl room' (fun t => u (t+3))
  have erase : entered base c = entered base (callState base s 0) := entered_call base s (u 0 19)
  rw [erase] at ran
  refine ⟨3+n, [⟨s.rip,0,0,false,[]⟩,⟨base+101,0,0,false,[]⟩,⟨base+104,s.reg 4-8,8,true,[]⟩]++es,
    Isa.Abi.run_append (env base) 3 n u s c _ _ _ ranHead ran,?_⟩
  intro e he
  rcases List.mem_append.mp he with first | rest
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at first
    rcases first with rfl | rfl | rfl <;> simp [Effects]
  · have h := events e rest
    have slot : c.reg 4-8 = s.reg 4-16 := by
      change s.reg 4-8-8 = s.reg 4-16
      bv_omega
    rw [slot] at h
    rcases h with quiet | word | byte
    · exact Or.inl quiet
    · right; left
      refine ⟨word.1,?_⟩
      cases st : e.isStore <;> simp_all
    · cases byte.2.2

def resumed (base : W) (s : State) : State :=
  let s := move s (base+112) 6 (s.reg 1)
  let s := move s (base+115) 1 (s.reg 2)
  let s := move s (base+118) 2 (s.reg 0)
  {compareState s (base+121) 32 (W.ext (s.reg 2) 0 32) 1 with
    rip := if (s.reg 2).toNat % 2^32 = 1 then base+157 else base+123}

theorem resume_run (base : W) (s : State) (pc : s.rip = base+109) :
    RunWith (Effects [] [] []) (env base) s (resumed base s) := by
  apply RunWith.trans (RunWith.one (fun u => step109 base s u pc) (by simp [Effects]))
  apply RunWith.trans (RunWith.one (fun u => step112 base _ u rfl) (by simp [Effects]))
  apply RunWith.trans (RunWith.one (fun u => step115 base _ u rfl) (by simp [Effects]))
  apply RunWith.trans (RunWith.one (fun u => step118 base _ u rfl) (by simp [Effects]))
  apply RunWith.one (e := ⟨base+121,0,0,false,[]⟩)
  · intro u
    have eq1 : W.ext (W.ext (s.reg 0) 0 32-1) 0 32 = 0 ↔ (s.reg 0).toNat % 2^32 = 1 := by
      simp only [W.ext]
      bv_omega
    by_cases one : (s.reg 0).toNat % 2^32 = 1 <;>
      simpa only [resumed,compareState,move,setAll,Nat.reduceEqDiff,↓reduceIte,eq1,one,W.ofBool,
        decide_true,decide_false,Bool.false_eq_true,show (1 : W) ≠ 0 by decide,ne_eq,not_true_eq_false,not_false_eq_true] using
        step121 base (compareState (move (move (move s (base+112) 6 (s.reg 1))
          (base+115) 1 (s.reg 2)) (base+118) 2 (s.reg 0))
          (base+121) 32 (W.ext (s.reg 0) 0 32) 1) u rfl
  · simp [Effects]

def combined (base : W) (s : State) : State :=
  let s := move s (base+159) 2 (W.ext (s.reg 1) 0 32)
  let s := {s with rip := base+131}
  let s := arithmetic32 s (base+137) 3 (W.ext (s.reg 3) 0 32) 128 true
  let s := shlState s (base+140) 0
  arithmetic32 s (base+142) 2 (W.ext (s.reg 2) 0 32) (W.ext (s.reg 3) 0 32) false

theorem combine_run (base : W) (s : State) (pc : s.rip = base+157) :
    RunWith (Effects [] [] []) (env base) s (combined base s) := by
  intro u
  let a := move s (base+159) 2 (W.ext (s.reg 1) 0 32)
  let b := {a with rip := base+131}
  let c := arithmetic32 b (base+137) 3 (W.ext (b.reg 3) 0 32) 128 true
  let d := shlState c (base+140) (u 3 19)
  have erase : arithmetic32 d (base+142) 2 (W.ext (d.reg 2) 0 32) (W.ext (d.reg 3) 0 32) false = combined base s := by
    simp only [d,c,b,a,combined,arithmetic32,shlState,move,setAll,Nat.reduceEqDiff,↓reduceIte]
    congr 1
    funext l
    by_cases h : l = 19 <;> simp [h]
  refine ⟨5,[⟨s.rip,0,0,false,[]⟩,⟨base+159,0,0,false,[]⟩,⟨base+131,0,0,false,[]⟩,
    ⟨base+137,0,0,false,[]⟩,⟨base+140,0,0,false,[]⟩],?_,?_⟩
  · have h0 := step157 base s (u 0) pc
    have h1 := step159 base a (u 1) rfl
    have h2 := step131 base b (u 2) rfl
    have h3 := step137 base c (u 3) rfl
    have h4 := step140 base d (u 4) rfl
    dsimp only [a,b,c,d] at h1 h2 h3 h4 erase
    simp only [run,Nat.reduceAdd,h0,h1,h2,h3,h4,erase]
    rfl
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [Effects]

end ProcessorLeb128
