-- SPDX-License-Identifier: Apache-2.0
import ProcessorCopy
open Isa Isa.Core Isa.X86
open ProcessorRun (move retState RunWith)
namespace ProcessorCopyReturn
open ProcessorCopy (bs env)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write

def lanes : List Loc := (List.range 16).flatMap fun r => (List.range 6).map fun l => Loc.v r (l+2)
def upper (g : Loc → W) : Loc → W := fun l => if l ∈ lanes then 0 else g l
private theorem lanes_high (l : Loc) (small : l < 32) : l ∉ lanes := by
  intro h
  obtain ⟨r,_,inside⟩ := List.mem_flatMap.mp h
  obtain ⟨j,_,eq⟩ := List.mem_map.mp inside
  change 32+8*r+(j+2) = l at eq
  apply Nat.not_le_of_lt small
  rw [← eq]
  omega
private theorem upper_low (g : Loc → W) (l : Loc) (small : l < 32) : upper g l = g l := by
  simp only [upper,ite_eq_right (lanes_high l small)]
private theorem setAll_zero (ls : List Loc) (g : Loc → W) (l : Loc) :
    setAll g (ls.map fun r => (r,0)) l = if l ∈ ls then 0 else g l := by
  induction ls generalizing g with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons,setAll,ih,List.mem_cons]
    by_cases h : l ∈ rest <;> by_cases q : l = a <;> simp [h,q]

def cleared (s : State) (nx : W) : State := {s with reg := upper s.reg,rip := nx}
def popped (s : State) (nx : W) (r : Loc) : State :=
  {s with reg := setAll s.reg [(4,s.reg 4+8),(r,s.mem.word (s.reg 4) 8 0)],rip := nx}

private theorem decoded_at (base : W) (o len : Nat) (i : Instr)
    (small : o < 2^64) (dec : decode (bs.drop o) = some (i,len)) :
    (env base).code (base+BitVec.ofNat 64 o) = some (i.seenBy Observer.standard,base+BitVec.ofNat 64 (o+len)) :=
  ProcessorRun.code_at bs base Observer.standard o len i small dec

private theorem step300 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+300) :
    step (env base) u s = some (move s (base+305) 0 (s.mem.word (s.reg 4+32) 8 0),⟨s.rip,s.reg 4+32,8,false,[s.mem.word (s.reg 4+32) 8 0]⟩) := by
  have h := decoded_at base 300 5 {mn := .s .mov,ops := [.r 0 64,.mem {base := some 4,disp := 32,size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base+300) = some ({mn := .s .mov,ops := [.r 0 64,.mem {base := some 4,disp := 32,size := 8}]},base+305) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 4+32).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step305 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+305) :
    step (env base) u s = some (move s (base+310) 2 (s.mem.word (s.reg 4+40) 8 0),⟨s.rip,s.reg 4+40,8,false,[s.mem.word (s.reg 4+40) 8 0]⟩) := by
  have h := decoded_at base 305 5 {mn := .s .mov,ops := [.r 2 64,.mem {base := some 4,disp := 40,size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base+305) = some ({mn := .s .mov,ops := [.r 2 64,.mem {base := some 4,disp := 40,size := 8}]},base+310) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 4+40).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step310 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+310) :
    step (env base) u s = some (move s (base+315) 1 (s.mem.word (s.reg 4+48) 8 0),⟨s.rip,s.reg 4+48,8,false,[s.mem.word (s.reg 4+48) 8 0]⟩) := by
  have h := decoded_at base 310 5 {mn := .s .mov,ops := [.r 1 64,.mem {base := some 4,disp := 48,size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base+310) = some ({mn := .s .mov,ops := [.r 1 64,.mem {base := some 4,disp := 48,size := 8}]},base+315) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 4+48).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step315 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+315) :
    step (env base) u s = some (move s (base+323) 4 (s.reg 4+136),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 315 8 {mn := .s .lea,ops := [.r 4 64,.mem {base := some 4,disp := 136}]} (by decide) (by decide +kernel)
  change (env base).code (base+315) = some ({mn := .s .lea,ops := [.r 4 64,.mem {base := some 4,disp := 136}]},base+323) at h
  rw [step,pc,h,← pc]
  rfl

private theorem step323 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+323) :
    step (env base) u s = some (popped s (base+324) 5,⟨s.rip,s.reg 4,8,false,[s.mem.word (s.reg 4) 8 0]⟩) := by
  have h := decoded_at base 323 1 {mn := .s .pop,ops := [.r 5 64]} (by decide) (by decide +kernel)
  change (env base).code (base+323) = some ({mn := .s .pop,ops := [.r 5 64]},base+324) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 4).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step324 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+324) :
    step (env base) u s = some (popped s (base+325) 3,⟨s.rip,s.reg 4,8,false,[s.mem.word (s.reg 4) 8 0]⟩) := by
  have h := decoded_at base 324 1 {mn := .s .pop,ops := [.r 3 64]} (by decide) (by decide +kernel)
  change (env base).code (base+324) = some ({mn := .s .pop,ops := [.r 3 64]},base+325) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 4).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step325 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+325) :
    step (env base) u s = some (cleared s (base+328),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 325 3 {mn := .v .vzeroupper} (by decide) (by decide +kernel)
  change (env base).code (base+325) = some ({mn := .v .vzeroupper},base+328) at h
  rw [step,pc,h,← pc]
  change (some ({s with reg := setAll s.reg (lanes.map fun l => (l,0)),rip := base+328},⟨s.rip,0,0,false,[]⟩) : Option (State × Event)) = _
  have exactReg : setAll s.reg (lanes.map fun l => (l,0)) = upper s.reg := by
    funext l
    exact setAll_zero lanes s.reg l
  rw [exactReg]
  rfl

private theorem step328 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+328) :
    step (env base) u s = some (retState s,⟨s.rip,s.reg 4,8,false,[]⟩) := by
  apply ProcessorRun.ret
  have h := decoded_at base 328 1 {mn := .s .ret} (by decide) (by decide +kernel)
  change (env base).code (base+328) = some ({mn := .s .ret},base+329) at h
  rw [pc]
  exact h

def raw (base : W) (s : State) : State :=
  let a := move s (base+305) 0 (s.mem.word (s.reg 4+32) 8 0)
  let b := move a (base+310) 2 (a.mem.word (a.reg 4+40) 8 0)
  let c := move b (base+315) 1 (b.mem.word (b.reg 4+48) 8 0)
  let d := move c (base+323) 4 (c.reg 4+136)
  let e := popped d (base+324) 5
  let f := popped e (base+325) 3
  retState (cleared f (base+328))
def output (s : State) : State :=
  let g := setAll s.reg [(0,s.mem.word (s.reg 4+32) 8 0),
    (2,s.mem.word (s.reg 4+40) 8 0),(1,s.mem.word (s.reg 4+48) 8 0),
    (5,s.mem.word (s.reg 4+136) 8 0),(3,s.mem.word (s.reg 4+144) 8 0)]
  {reg := fun l => if l = 4 then s.reg 4+160 else upper g l
   mem := s.mem
   rip := s.mem.word (s.reg 4+152) 8 0}
-- The return restores these fields from its own entry stack.
theorem restores (s : State) :
    (output s).reg 4 = s.reg 4+160 ∧ (output s).rip = s.mem.word (s.reg 4+152) 8 0 ∧
    (output s).reg 0 = s.mem.word (s.reg 4+32) 8 0 ∧
    (output s).reg 2 = s.mem.word (s.reg 4+40) 8 0 ∧
    (output s).reg 1 = s.mem.word (s.reg 4+48) 8 0 ∧
    (output s).reg 5 = s.mem.word (s.reg 4+136) 8 0 ∧
    (output s).reg 3 = s.mem.word (s.reg 4+144) 8 0 := by
  simp [output,upper_low,setAll]

def Access (s : State) (e : Event) : Prop :=
  e.isStore = false ∧ (e.size = 0 ∨ e.size = 8 ∧
    e.addr ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152])

private theorem raw_exact (base : W) (s : State) : raw base s = output s := by
  simp only [raw,output,move,popped,cleared,retState,setAll,Nat.reduceEqDiff,↓reduceIte]
  simp only [upper_low _ 4 (by decide),Nat.reduceEqDiff,↓reduceIte,BitVec.add_assoc]
  congr 1
  funext l
  by_cases sp : l = 4
  · simp [sp]
  · simp only [sp,↓reduceIte,upper]
    by_cases zero : l ∈ lanes
    · simp [zero]
    · simp only [zero,↓reduceIte]
      by_cases r0 : l=0 <;> by_cases r1 : l=1 <;> by_cases r2 : l=2 <;>
        by_cases r3 : l=3 <;> by_cases r5 : l=5 <;> simp_all

private theorem run (base : W) (s : State) (pc : s.rip = base+300) :
    RunWith (Access s) (env base) s (raw base s) := by
  apply RunWith.trans (RunWith.one (fun u => step300 base _ u pc) ⟨rfl,Or.inr ⟨rfl,by simp⟩⟩)
  apply RunWith.trans (RunWith.one (fun u => step305 base _ u rfl) ⟨rfl,Or.inr ⟨rfl,by simp [move]⟩⟩)
  apply RunWith.trans (RunWith.one (fun u => step310 base _ u rfl) ⟨rfl,Or.inr ⟨rfl,by simp [move]⟩⟩)
  apply RunWith.trans (RunWith.one (fun u => step315 base _ u rfl) ⟨rfl,Or.inl rfl⟩)
  apply RunWith.trans (RunWith.one (fun u => step323 base _ u rfl) ⟨rfl,Or.inr ⟨rfl,by simp [move]⟩⟩)
  apply RunWith.trans (RunWith.one (fun u => step324 base _ u rfl) ⟨rfl,Or.inr ⟨rfl,by simp [popped,move,setAll,BitVec.add_assoc]⟩⟩)
  apply RunWith.trans (RunWith.one (fun u => step325 base _ u rfl) ⟨rfl,Or.inl rfl⟩)
  exact RunWith.one (fun u => step328 base _ u rfl) ⟨rfl,Or.inr ⟨rfl,by simp [cleared,upper_low,popped,move,setAll,BitVec.add_assoc]⟩⟩

theorem result (base : W) (s : State) (u : Nat → Loc → W)
    (image : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base+300) :
    ∃ n es, runM X86.fetch Observer.standard n u s = some (output s,es) ∧
      ∀ e ∈ es, Access s e ∧ (ProcessorRun.image bs).Runs base e := by
  obtain ⟨n,es,ran,safe⟩ := run base s pc u
  have inside := ProcessorRun.run_inside bs base Observer.standard n u s _ es ran
  have miss e (he : e ∈ es) : Isa.Link.Misses (ProcessorRun.image bs) base e := by
    intro store
    have no := (safe e he).1
    simp [store] at no
  have fetched := ProcessorRun.run_loaded bs base Observer.standard n u s _ es image ran miss
  rw [raw_exact] at fetched
  exact ⟨n,es,fetched,fun e he => ⟨safe e he,inside e he⟩⟩

#print axioms result
end ProcessorCopyReturn
