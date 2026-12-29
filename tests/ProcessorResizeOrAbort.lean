-- SPDX-License-Identifier: Apache-2.0
import ProcessorRun
open Isa Isa.Core Isa.X86
open ProcessorRun (move compareState RunWith retState)
namespace ProcessorResizeOrAbort
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
-- INPUTS

def env (base : W) : Env := (ProcessorRun.codeEnv bs base).seenBy Observer.standard
private theorem decoded_at (base : W) (offset len : Nat) (i : Instr)
    (small : offset < 2^64) (dec : decode (bs.drop offset) = some (i,len)) :
    (env base).code (base + BitVec.ofNat 64 offset) =
      some (i.seenBy Observer.standard, base + BitVec.ofNat 64 (offset+len)) :=
  ProcessorRun.code_at bs base Observer.standard offset len i small dec

private theorem trunc (v : W) : W.ext v 0 64 = v := by
  simp [W.ext,Nat.mod_eq_of_lt v.isLt]

def down (s : State) (nx : W) : State :=
  {s with reg := setAll s.reg [(4,s.reg 4-8),(16,Op.eval (.borrow 64) (s.reg 4) 8 0),
    (19,Op.eval (.ovfSub 64) (s.reg 4) 8 0),(17,W.ofBool (s.reg 4-8=0)),(18,W.ext (s.reg 4-8) 63 1)],rip := nx}
def up (s : State) (nx : W) : State :=
  {s with reg := setAll s.reg [(4,s.reg 4+8),(16,Op.eval (.carry 64) (s.reg 4) 8 0),
    (19,Op.eval (.ovfAdd 64) (s.reg 4) 8 0),(17,W.ofBool (s.reg 4+8=0)),(18,W.ext (s.reg 4+8) 63 1)],rip := nx}
def called (s : State) (base : W) : State :=
  {reg := setAll s.reg [(4,s.reg 4-8)],mem := s.mem.write (s.reg 4-8) 8 [base+18],rip := base+48}

private theorem step0 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+0) :
    step (env base) u s = some (down s (base+4),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 0 4 {mn := .s .sub,ops := [.r 4 64,.imm 8]} (by decide) (by decide +kernel)
  change (env base).code (base+0) = some ({mn := .s .sub,ops := [.r 4 64,.imm 8]},base+4) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

private theorem step4 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+4) :
    step (env base) u s = some (compareState s (base+7) 64 (s.reg 4) (s.reg 15),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 4 3 {mn := .s .cmp,ops := [.r 4 64,.r 15 64]} (by decide) (by decide +kernel)
  change (env base).code (base+4) = some ({mn := .s .cmp,ops := [.r 4 64,.r 15 64]},base+7) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (⟨setAll s.reg [(16, Op.eval (.borrow 64) (s.reg 4) (s.reg 15) 0),
    (19,Op.eval (.ovfSub 64) (s.reg 4) (s.reg 15) 0),(17,W.ofBool (s.reg 4-(s.reg 15)=0)),
    (18,W.ext (s.reg 4-(s.reg 15)) 63 1)],s.mem,_⟩,_) : Option (State × Event)) = _
  simp only [compareState,trunc]
  rfl

private theorem step18 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+18) :
    step (env base) u s = some (compareState s (base+22) 64 (s.reg 0) 1,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 18 4 {mn := .s .cmp,ops := [.r 0 64,.imm 1]} (by decide) (by decide +kernel)
  change (env base).code (base+18) = some ({mn := .s .cmp,ops := [.r 0 64,.imm 1]},base+22) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (⟨setAll s.reg [(16, Op.eval (.borrow 64) (s.reg 0) (1) 0),
    (19,Op.eval (.ovfSub 64) (s.reg 0) (1) 0),(17,W.ofBool (s.reg 0-(1)=0)),
    (18,W.ext (s.reg 0-(1)) 63 1)],s.mem,_⟩,_) : Option (State × Event)) = _
  simp only [compareState,trunc]
  rfl

private theorem step24 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+24) :
    step (env base) u s = some (move s (base+27) 0 (s.reg 2),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 24 3 {mn := .s .mov,ops := [.r 0 64,.r 2 64]} (by decide) (by decide +kernel)
  change (env base).code (base+24) = some ({mn := .s .mov,ops := [.r 0 64,.r 2 64]},base+27) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

private theorem step27 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+27) :
    step (env base) u s = some (up s (base+31),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 27 4 {mn := .s .add,ops := [.r 4 64,.imm 8]} (by decide) (by decide +kernel)
  change (env base).code (base+27) = some ({mn := .s .add,ops := [.r 4 64,.imm 8]},base+31) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

private theorem step7 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+7)
    (cc : s.reg 18 ^^^ s.reg 19 = 0) :
    step (env base) u s = some ({s with rip := base+13},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 7 6 {mn := .s (.jcc .l),ops := [.rel 211779]} (by decide) (by decide +kernel)
  change (env base).code (base+7) = some ({mn := .s (.jcc .l),ops := [.rel 211779]},base+13) at h
  rw [step,pc,h]
  rw [← pc]
  change some ({s with rip := if s.reg 18 ^^^ s.reg 19 = 0 then base+13 else base+13+211779},_) = _
  rw [cc]
  rfl

private theorem step13 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+13) :
    step (env base) u s = some (called s base,⟨s.rip,s.reg 4-8,8,true,[]⟩) := by
  have h := decoded_at base 13 5 {mn := .s .call,ops := [.rel 30]} (by decide) (by decide +kernel)
  change (env base).code (base+13) = some ({mn := .s .call,ops := [.rel 30]},base+18) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4-8).toNat % 1 == 0) && true then
    some (⟨setAll s.reg [(4,s.reg 4-8)],s.mem.write (s.reg 4-8) 8 [base+18],base+18+30⟩,
      ⟨s.rip,s.reg 4-8,8,true,[]⟩) else none : Option (State × Event)) = _
  simp only [Nat.mod_one]
  change (some (⟨setAll s.reg [(4,s.reg 4-8)],s.mem.write (s.reg 4-8) 8 [base+18],base+18+30⟩,_) : Option (State × Event)) = _
  simp only [BitVec.add_assoc]
  rfl

private theorem step22 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+22) (cc : s.reg 17 = 0) :
    step (env base) u s = some ({s with rip := base+24},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 22 2 {mn := .s (.jcc .e),ops := [.rel 8]} (by decide) (by decide +kernel)
  change (env base).code (base+22) = some ({mn := .s (.jcc .e),ops := [.rel 8]},base+24) at h
  rw [step,pc,h]
  rw [← pc]
  change some ({s with rip := if s.reg 17 = 0 then base+24 else base+24+8},_) = _
  rw [cc]
  rfl

private theorem step31 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+31) :
    step (env base) u s = some (retState s,⟨s.rip,s.reg 4,8,false,[]⟩) := by
  apply ProcessorRun.ret
  have h := decoded_at base 31 1 {mn := .s .ret} (by decide) (by decide +kernel)
  change (env base).code (base+31) = some ({mn := .s .ret},base+32) at h
  rw [pc]
  exact h

-- A nonnegative ordered subtraction has neither a negative result nor signed overflow.
private theorem comparison_safe (a b : W) (small : a.toNat < 2^63) (le : b.toNat ≤ a.toNat) :
    W.ext (a-b) 63 1 ^^^ Op.eval (.ovfSub 64) a b 0 = 0 := by
  have ba := a.isLt
  have bb := b.isLt
  have diff : (a-b).toNat = a.toNat-b.toNat := by rw [BitVec.toNat_sub]; omega
  have neg : W.ext (a-b) 63 1 = 0 := by
    simp only [W.ext,diff,Nat.shiftRight_eq_div_pow]
    rw [Nat.div_eq_of_lt (by omega)]
    rfl
  have aval : W.sval a 64 = (a.toNat : Int) := by
    simp only [W.sval,Nat.mod_eq_of_lt ba]
    rw [ite_eq_left (by omega)]
  have bval : W.sval b 64 = (b.toNat : Int) := by
    simp only [W.sval,Nat.mod_eq_of_lt bb]
    rw [ite_eq_left (by omega)]
  have ovf : Op.eval (.ovfSub 64) a b 0 = 0 := by
    change W.ofBool (2 * (W.sval a 64-W.sval b 64-(((0 : W).toNat % 2 : Nat) : Int)) < -(2^64 : Nat) ||
      (2^64 : Nat) ≤ 2 * (W.sval a 64-W.sval b 64-(((0 : W).toNat % 2 : Nat) : Int))) = 0
    rw [aval,bval]
    simp [W.ofBool]
    omega
  rw [neg,ovf]
  rfl

def StackRoom (s : State) : Prop :=
  8 ≤ (s.reg 4).toNat ∧ (s.reg 4).toNat < 2^63 ∧ (s.reg 15).toNat ≤ (s.reg 4).toNat-8

def checked (base : W) (s : State) : State :=
  compareState (down s (base+4)) (base+7) 64 (s.reg 4-8) (s.reg 15)
def entryRaw (base : W) (s : State) : State := called {checked base s with rip := base+13} base

def entryOutput (base : W) (s : State) : State :=
  {reg := setAll s.reg [(4,s.reg 4-16),(16,Op.eval (.borrow 64) (s.reg 4-8) (s.reg 15) 0),
    (19,Op.eval (.ovfSub 64) (s.reg 4-8) (s.reg 15) 0),
    (17,W.ofBool (s.reg 4-8-s.reg 15=0)),(18,W.ext (s.reg 4-8-s.reg 15) 63 1)]
   mem := s.mem.write (s.reg 4-16) 8 [base+18]
   rip := base+48}

private theorem entry_exact (base : W) (s : State) : entryRaw base s = entryOutput base s := by
  have sub : s.reg 4-8-8 = s.reg 4-16 := by bv_omega
  simp only [entryRaw,entryOutput,called,checked,down,compareState,setAll,Nat.reduceEqDiff,↓reduceIte,trunc]
  congr 1
  · funext l
    by_cases h4 : l = 4 <;> by_cases h16 : l = 16 <;> by_cases h17 : l = 17 <;>
      by_cases h18 : l = 18 <;> by_cases h19 : l = 19 <;>
      simp [h4,h16,h17,h18,h19] <;> try bv_omega
  · rw [sub]

def EntryAccess (s : State) (e : Event) : Prop :=
  (e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧ e.isStore = true ∧ e.addr = s.reg 4-16)

private theorem entry_run (base : W) (s : State) (pc : s.rip = base) (room : StackRoom s) :
    RunWith (EntryAccess s) (env base) s (entryRaw base s) := by
  have cc : (checked base s).reg 18 ^^^ (checked base s).reg 19 = 0 := by
    change W.ext (s.reg 4-8-s.reg 15) 63 1 ^^^ Op.eval (.ovfSub 64) (s.reg 4-8) (s.reg 15) 0 = 0
    have val : (s.reg 4-8).toNat = (s.reg 4).toNat-8 := by
      rw [BitVec.toNat_sub]
      have := (s.reg 4).isLt
      have := room.1
      change (2^64-8+(s.reg 4).toNat)%2^64 = (s.reg 4).toNat-8
      omega
    apply comparison_safe
    · rw [val]; have := room.2.1; omega
    · rw [val]; exact room.2.2
  apply RunWith.trans (RunWith.one (fun u => step0 base _ u (by simpa using pc)) (Or.inl ⟨rfl,rfl⟩))
  apply RunWith.trans (RunWith.one (fun u => step4 base _ u rfl) (Or.inl ⟨rfl,rfl⟩))
  change RunWith _ _ (checked base s) _
  apply RunWith.trans (RunWith.one (fun u => step7 base _ u rfl cc) (Or.inl ⟨rfl,rfl⟩))
  exact RunWith.one (fun u => step13 base _ u rfl) (Or.inr ⟨rfl,rfl,by change s.reg 4-8-8=s.reg 4-16; bv_omega⟩)

def EntrySeparate (base : W) (s : State) : Prop :=
  ∀ i < bs.length, 8 ≤ (base+BitVec.ofNat 64 i-(s.reg 4-16)).toNat

theorem enters (base : W) (s : State) (u : Nat → Loc → W)
    (loaded : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base)
    (room : StackRoom s) (code : EntrySeparate base s) :
    ∃ n es, runM X86.fetch Observer.standard n u s = some (entryOutput base s,es) ∧
      ∀ e ∈ es, EntryAccess s e ∧ (ProcessorRun.image bs).Runs base e := by
  obtain ⟨n,es,ran,safe⟩ := entry_run base s pc room u
  have inside := ProcessorRun.run_inside bs base Observer.standard n u s _ es ran
  have miss e (he : e ∈ es) : Isa.Link.Misses (ProcessorRun.image bs) base e := by
    intro store i hi
    rcases safe e he with ⟨_,no⟩ | ⟨size,_,addr⟩
    · simp [store] at no
    · rw [size,addr]
      exact Nat.not_lt.mpr (code i hi)
  have fetched := ProcessorRun.run_loaded bs base Observer.standard n u s _ es loaded ran miss
  rw [entry_exact] at fetched
  exact ⟨n,es,fetched,fun e he => ⟨safe e he,inside e he⟩⟩

#print axioms enters

def resumeOutput (s : State) : State :=
  {reg := setAll s.reg [(0,s.reg 2),(4,s.reg 4+16),
    (16,Op.eval (.carry 64) (s.reg 4) 8 0),(19,Op.eval (.ovfAdd 64) (s.reg 4) 8 0),
    (17,W.ofBool (s.reg 4+8=0)),(18,W.ext (s.reg 4+8) 63 1)]
   mem := s.mem
   rip := s.mem.word (s.reg 4+8) 8 0}

def resumeRaw (base : W) (s : State) : State :=
  let cmp := compareState s (base+22) 64 (s.reg 0) 1
  let moved := move {cmp with rip := base+24} (base+27) 0 (s.reg 2)
  retState (up moved (base+31))

def ResumeAccess (s : State) (e : Event) : Prop :=
  (e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧ e.isStore = false ∧ e.addr = s.reg 4+8)

private theorem resume_exact (base : W) (s : State) : resumeRaw base s = resumeOutput s := by
  simp only [resumeRaw,resumeOutput,retState,up,move,compareState,setAll]
  congr 1
  funext l
  by_cases h0 : l = 0 <;> by_cases h4 : l = 4 <;> by_cases h16 : l = 16 <;>
    by_cases h17 : l = 17 <;> by_cases h18 : l = 18 <;> by_cases h19 : l = 19 <;>
    simp [h0,h4,h16,h17,h18,h19] <;> try bv_omega

private theorem resume_run (base : W) (s : State) (pc : s.rip = base+18) (success : s.reg 0 = 0) :
    RunWith (ResumeAccess s) (env base) s (resumeRaw base s) := by
  have cc : (compareState s (base+22) 64 (s.reg 0) 1).reg 17 = 0 := by
    simp [compareState,setAll,success,W.ofBool] <;> decide +kernel
  apply RunWith.trans (RunWith.one (fun u => step18 base _ u pc) (Or.inl ⟨rfl,rfl⟩))
  apply RunWith.trans (RunWith.one (fun u => step22 base _ u rfl cc) (Or.inl ⟨rfl,rfl⟩))
  apply RunWith.trans (RunWith.one (fun u => step24 base _ u rfl) (Or.inl ⟨rfl,rfl⟩))
  apply RunWith.trans (RunWith.one (fun u => step27 base _ u rfl) (Or.inl ⟨rfl,rfl⟩))
  exact RunWith.one (fun u => step31 base _ u rfl) (Or.inr ⟨rfl,rfl,rfl⟩)

theorem resumes (base : W) (s : State) (u : Nat → Loc → W)
    (loaded : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base+18) (success : s.reg 0 = 0) :
    ∃ n es, runM X86.fetch Observer.standard n u s = some (resumeOutput s,es) ∧
      ∀ e ∈ es, ResumeAccess s e ∧ (ProcessorRun.image bs).Runs base e := by
  obtain ⟨n,es,ran,safe⟩ := resume_run base s pc success u
  have inside := ProcessorRun.run_inside bs base Observer.standard n u s _ es ran
  have fetched := ProcessorRun.run_loaded bs base Observer.standard n u s _ es loaded ran (by
    intro e he store
    rcases safe e he with ⟨_,no⟩ | ⟨_,no,_⟩ <;> simp [store] at no)
  rw [resume_exact] at fetched
  exact ⟨n,es,fetched,fun e he => ⟨safe e he,inside e he⟩⟩

#print axioms resumes

theorem entry_register (base : W) (s : State) (l : Loc) (h : l ∉ [4,16,17,18,19]) :
    (entryOutput base s).reg l = s.reg l := by
  simp only [entryOutput,setAll]
  simp_all

theorem entry_sp (base : W) (s : State) : (entryOutput base s).reg 4 = s.reg 4-16 := rfl

theorem entry_memory (base : W) (s : State) :
    (entryOutput base s).mem = s.mem.write (s.reg 4-16) 8 [base+18] := rfl

theorem entry_return (base : W) (s : State) :
    (entryOutput base s).mem.word ((entryOutput base s).reg 4) 8 0 = base+18 := by
  rw [entry_sp,entry_memory,ProcessorRun.word_write]

theorem entry_outer_return (base : W) (s : State) :
    (entryOutput base s).mem.word (s.reg 4) 8 0 = s.mem.word (s.reg 4) 8 0 := by
  rw [entry_memory]
  apply ProcessorRun.word_outside
  intro j hj
  have sub : s.reg 4+BitVec.ofNat 64 j-(s.reg 4-16) = BitVec.ofNat 64 j+16 := by bv_omega
  rw [sub,BitVec.toNat_add,BitVec.toNat_ofNat]
  change 8 ≤ (j%2^64+16)%2^64
  omega

theorem entry_loaded (base : W) (s : State)
    (loaded : (ProcessorRun.image bs).In base s.mem) (code : EntrySeparate base s) :
    (ProcessorRun.image bs).In base (entryOutput base s).mem := by
  intro i v hv
  change (entryOutput base s).mem (base+BitVec.ofNat 64 i) = v
  rw [entry_memory]
  simp only [Mem.write]
  have iBound : i < bs.length := by
    exact List.getElem?_eq_some_iff.mp hv |>.1
  rw [ite_eq_right (Nat.not_lt.mpr (code i iBound))]
  exact loaded i v hv

#print axioms entry_register
#print axioms entry_sp
#print axioms entry_memory
#print axioms entry_return
#print axioms entry_outer_return
#print axioms entry_loaded

end ProcessorResizeOrAbort
