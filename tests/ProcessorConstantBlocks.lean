-- SPDX-License-Identifier: Apache-2.0
import ProcessorConstantMachine
open Isa Isa.Core
open ProcessorRun (RunWith move compareState)
namespace ProcessorConstant
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] Mem.word Mem.write

def Effects (stores bytes words : List W) (e : Event) : Prop :=
  (e.size = 0 ∧ e.isStore = false) ∨
  (e.size = 8 ∧ e.addr ∈ if e.isStore then stores else words) ∨
  (e.size = 1 ∧ e.isStore = false ∧ e.addr ∈ bytes)

def saved (base : W) (s : State) := pushState s (base+1) (s.reg 3)
def reserved (base : W) (s : State) := arithmetic (saved base s) (base+5) 4 (s.reg 4-8) 16 true
def checked (base : W) (s : State) := compareState (reserved base s) (base+8) 64 (s.reg 4-24) (s.reg 15)
def entered (base : W) (s : State) :=
  {testState (checked base s) (base+17) with rip := if s.reg 6 = 0 then base+29 else base+19}

def StackRoom (s : State) : Prop :=
  24 ≤ (s.reg 4).toNat ∧ (s.reg 4).toNat < 2^63 ∧ (s.reg 15).toNat ≤ (s.reg 4).toNat-24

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

def advance (base : W) (s : State) : State :=
  let s := move s (base+23) 1 (s.reg 7+1)
  let s := move s (base+27) 6 (s.reg 6+(-1))
  {s with rip := base+37}

theorem advance_run (base : W) (s : State) (pc : s.rip = base+19) :
    RunWith (Effects [] [] []) (env base) s (advance base s) := by
  apply RunWith.trans (RunWith.one (fun u => step19 base _ u pc) (by
    simp [Effects]))
  apply RunWith.trans (RunWith.one (fun u => step23 base _ u rfl) (by
    simp [Effects]))
  exact RunWith.one (fun u => step27 base _ u rfl) (by
    simp [Effects])

def zero (base : W) (s : State) : State :=
  let s := ProcessorRun.zeroState s (base+31)
  let s := arithmetic s (base+35) 4 (s.reg 4) 16 false
  let s := popState s (base+36)
  ProcessorRun.retState s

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

def positive (base : W) (s : State) : State :=
  let s := move s (base+49) 0 (s.reg 3)
  let s := arithmetic s (base+53) 4 (s.reg 4) 16 false
  let s := popState s (base+54)
  ProcessorRun.retState s

theorem positive_run (base : W) (s : State) (pc : s.rip = base+46) :
    RunWith (Effects [] [] [s.reg 4+16,s.reg 4+24]) (env base) s (positive base s) := by
  apply RunWith.trans (RunWith.one (fun u => step46 base _ u pc) (by
    simp [Effects]))
  apply RunWith.trans (RunWith.one (fun u => step49 base _ u rfl) (by
    simp [Effects]))
  apply RunWith.trans (RunWith.one (fun u => step53 base _ u rfl) (by
    simp [Effects,move,arithmetic,setAll]))
  exact RunWith.one (fun u => step54 base _ u rfl) (by
    simp [Effects,move,arithmetic,popState,setAll,BitVec.add_assoc])

def negative (base : W) (s : State) : State :=
  let s := move s (base+68) 2 (s.reg 3+(-128))
  let s := move s (base+71) 0 (s.reg 2)
  let s := arithmetic s (base+75) 4 (s.reg 4) 16 false
  let s := popState s (base+76)
  ProcessorRun.retState s

theorem negative_run (base : W) (s : State) (pc : s.rip = base+64) :
    RunWith (Effects [] [] [s.reg 4+16,s.reg 4+24]) (env base) s (negative base s) := by
  apply RunWith.trans (RunWith.one (fun u => step64 base _ u pc) (by
    simp [Effects]))
  apply RunWith.trans (RunWith.one (fun u => step68 base _ u rfl) (by
    simp [Effects]))
  apply RunWith.trans (RunWith.one (fun u => step71 base _ u rfl) (by
    simp [Effects]))
  apply RunWith.trans (RunWith.one (fun u => step75 base _ u rfl) (by
    simp [Effects,move,arithmetic,setAll]))
  exact RunWith.one (fun u => step76 base _ u rfl) (by
    simp [Effects,move,arithmetic,popState,setAll,BitVec.add_assoc])

def recurse (base : W) (s : State) : State :=
  let s := move s (base+80) 7 (s.reg 1)
  pushState s base (base+85)

theorem recurse_run (base : W) (s : State) (pc : s.rip = base+77) :
    RunWith (Effects [s.reg 4-8] [] []) (env base) s (recurse base s) := by
  apply RunWith.trans (RunWith.one (fun u => step77 base _ u pc) (by
    simp [Effects]))
  exact RunWith.one (fun u => step80 base _ u rfl) (by
    simp [Effects,move])

def selected (base : W) (s : State) : State :=
  let b := (s.mem (s.reg 7)).setWidth 64
  {compareState (move s (base+40) 3 b) (base+44) 64 b 64 with
    rip := if b.toNat < 64 then base+46 else base+55}

theorem select_run (base : W) (s : State) (pc : s.rip = base+37) :
    RunWith (Effects [] [s.reg 7] []) (env base) s (selected base s) := by
  apply RunWith.trans (RunWith.one (fun u => step37 base s u pc) (by simp [Effects]))
  apply RunWith.trans (RunWith.one (fun u => step40 base _ u rfl) (by simp [Effects]))
  apply RunWith.one (e := ⟨base+44,0,0,false,[]⟩)
  · intro u
    by_cases small : (s.mem (s.reg 7)).toNat % 18446744073709551616 < 64 <;>
      simpa [selected,compareState,move,setAll,Op.eval,W.ofBool,small] using step44 base
        (compareState (move s (base+40) 3 ((s.mem (s.reg 7)).setWidth 64)) (base+44) 64
          ((s.mem (s.reg 7)).setWidth 64) 64) u rfl
  · simp [Effects]

def compared (base : W) (s : State) : State :=
  {compareState s (base+62) 64 (s.reg 3) 128 with
    rip := if (s.reg 3).toNat < 128 then base+64 else base+77}

theorem compare_run (base : W) (s : State) (pc : s.rip = base+55) :
    RunWith (Effects [] [] []) (env base) s (compared base s) := by
  apply RunWith.trans (RunWith.one (fun u => step55 base s u pc) (by simp [Effects]))
  apply RunWith.one (e := ⟨base+62,0,0,false,[]⟩)
  · intro u
    by_cases small : (s.reg 3).toNat < 128 <;>
      simpa [compared,compareState,setAll,Op.eval,W.ofBool,Nat.mod_eq_of_lt (s.reg 3).isLt,small]
        using step62 base (compareState s (base+62) 64 (s.reg 3) 128) u rfl
  · simp [Effects]

-- Zero is a normal form for the overwritten overflow flag. combine_run proves
-- this output for every actual unspecified value supplied to SHL.
def combined (base : W) (s : State) : State :=
  let s := move s (base+88) 10 (s.reg 0)
  let s := shiftState s (base+92) 0
  let s := move s (base+96) 3 (s.reg 3+(-128))
  arithmetic s (base+99) 10 (s.reg 10) (s.reg 3) false

theorem combine_run (base : W) (s : State) (pc : s.rip = base+85) :
    RunWith (Effects [] [] []) (env base) s (combined base s) := by
  intro u
  let a := move s (base+88) 10 (s.reg 0)
  let b := shiftState a (base+92) (u 1 19)
  let c := move b (base+96) 3 (b.reg 3+(-128))
  have erase : arithmetic c (base+99) 10 (c.reg 10) (c.reg 3) false = combined base s := by
    simp only [c,b,a,combined,arithmetic,shiftState,move,setAll,Nat.reduceEqDiff,↓reduceIte]
    congr 1
    funext l
    by_cases h : l = 19 <;> simp [h]
  refine ⟨4,[⟨s.rip,0,0,false,[]⟩,⟨base+88,0,0,false,[]⟩,⟨base+92,0,0,false,[]⟩,⟨base+96,0,0,false,[]⟩],?_,?_⟩
  · have h0 := step85 base s (u 0) pc
    have h1 := step88 base a (u 1) rfl
    have h2 := step92 base b (u 2) rfl
    have h3 := step96 base c (u 3) rfl
    dsimp only [a,b,c] at h1 h2 h3 erase
    simp only [run,Nat.reduceAdd,h0,h1,h2,h3,erase]
    rfl
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [Effects]

def finished (base : W) (s : State) : State :=
  let s := move s (base+102) 0 (s.reg 10)
  let s := arithmetic s (base+106) 4 (s.reg 4) 16 false
  let s := popState s (base+107)
  ProcessorRun.retState s

theorem finish_run (base : W) (s : State) (pc : s.rip = base+99) :
    RunWith (Effects [] [] [s.reg 4+16,s.reg 4+24]) (env base) s (finished base s) := by
  apply RunWith.trans (RunWith.one (fun u => step99 base s u pc) (by simp [Effects]))
  apply RunWith.trans (RunWith.one (fun u => step102 base _ u rfl) (by simp [Effects]))
  apply RunWith.trans (RunWith.one (fun u => step106 base _ u rfl) (by simp [Effects,move,arithmetic,setAll]))
  exact RunWith.one (fun u => step107 base _ u rfl) (by simp [Effects,move,arithmetic,popState,setAll,BitVec.add_assoc])

end ProcessorConstant
