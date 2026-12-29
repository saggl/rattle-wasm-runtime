-- SPDX-License-Identifier: Apache-2.0
import ProcessorCopy
open Isa Isa.Core Isa.X86
open ProcessorRun (move compareState)
namespace ProcessorCloneResume
open ProcessorCopy (bs env)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write
private theorem trunc (x : W) : W.ext x 0 64 = x := by
  simp only [W.ext,Nat.shiftRight_zero,Nat.mod_eq_of_lt x.isLt,BitVec.ofNat_toNat,BitVec.setWidth_eq]
private theorem decoded_at (base : W) (o len : Nat) (i : Instr)
    (small : o < 2^64) (dec : decode (bs.drop o) = some (i,len)) :
    (env base).code (base+BitVec.ofNat 64 o) = some (i.seenBy Observer.standard,base+BitVec.ofNat 64 (o+len)) :=
  ProcessorRun.code_at bs base Observer.standard o len i small dec

def subtract (s : State) (nx : W) : State :=
  move (compareState s nx 64 (s.reg 0) (s.reg 5)) nx 0 (s.reg 0-s.reg 5)
def tested (s : State) (nx : W) : State :=
  {s with reg := setAll s.reg [(16,0),(19,0),(17,W.ofBool (s.reg 1=0)),(18,W.ext (s.reg 1) 63 1)],rip := nx}
def shifted (s : State) (nx v : W) : State :=
  {s with reg := setAll s.reg [(0,(s.reg 0 <<< (3 : Nat))),(16,W.ext (s.reg 0) 61 1),
    (17,W.ofBool ((s.reg 0 <<< (3 : Nat))=0)),(18,W.ext (s.reg 0 <<< (3 : Nat)) 63 1),(19,v)],rip := nx}

private theorem step83 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+83) :
    step (env base) u s = some (move s (base+88) 0 (s.mem.word (s.reg 4+48) 8 0),⟨s.rip,s.reg 4+48,8,false,[s.mem.word (s.reg 4+48) 8 0]⟩) := by
  have h := decoded_at base 83 5 {mn := .s .mov,ops := [.r 0 64,.mem {base := some 4,disp := 48,size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base+83) = some ({mn := .s .mov,ops := [.r 0 64,.mem {base := some 4,disp := 48,size := 8}]},base+88) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 4+48).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step88 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+88) :
    step (env base) u s = some (subtract s (base+91),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 88 3 {mn := .s .sub,ops := [.r 0 64,.r 5 64]} (by decide) (by decide +kernel)
  change (env base).code (base+88) = some ({mn := .s .sub,ops := [.r 0 64,.r 5 64]},base+91) at h
  rw [step,pc,h,← pc]
  change (some (⟨setAll s.reg [(0,s.reg 0-s.reg 5),(16,Op.eval (.borrow 64) (s.reg 0) (s.reg 5) 0),
    (19,Op.eval (.ovfSub 64) (s.reg 0) (s.reg 5) 0),(17,W.ofBool (s.reg 0-s.reg 5=0)),
    (18,W.ext (s.reg 0-s.reg 5) 63 1)],s.mem,_⟩,_) : Option (State × Event)) = _
  simp only [subtract,move,compareState,trunc,setAll]
  congr 1
  congr 1
  congr 1
  funext l
  by_cases a : l = 0 <;> by_cases b : l = 16 <;> by_cases c : l = 17 <;> by_cases d : l = 18 <;> by_cases e : l = 19 <;> simp_all

private theorem step91 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+91) :
    step (env base) u s = some (compareState s (base+99) 64 (s.reg 0) (s.mem.word (s.reg 4+128) 8 0),⟨s.rip,s.reg 4+128,8,false,[]⟩) := by
  have h := decoded_at base 91 8 {mn := .s .cmp,ops := [.r 0 64,.mem {base := some 4,disp := 128,size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base+91) = some ({mn := .s .cmp,ops := [.r 0 64,.mem {base := some 4,disp := 128,size := 8}]},base+99) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 4+128).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  change (some (⟨setAll s.reg [(16,Op.eval (.borrow 64) (s.reg 0) (s.mem.word (s.reg 4+128) 8 0) 0),
    (19,Op.eval (.ovfSub 64) (s.reg 0) (s.mem.word (s.reg 4+128) 8 0) 0),
    (17,W.ofBool (s.reg 0-s.mem.word (s.reg 4+128) 8 0=0)),
    (18,W.ext (s.reg 0-s.mem.word (s.reg 4+128) 8 0) 63 1)],s.mem,_⟩,_) : Option (State × Event)) = _
  simp only [compareState,trunc]
  rfl

private theorem step99 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+99) (cc : s.reg 17 ≠ 0) :
    step (env base) u s = some ({s with rip := base+101},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 99 2 {mn := .s (.jcc .ne),ops := [.rel 76]} (by decide) (by decide +kernel)
  change (env base).code (base+99) = some ({mn := .s (.jcc .ne),ops := [.rel 76]},base+101) at h
  rw [step,pc,h,← pc]
  change some ({s with rip := if W.ofBool (s.reg 17=0) = 0 then base+101 else base+101+76},_) = _
  simp only [W.ofBool,cc,decide_false]
  rfl

private theorem step101 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+101) :
    step (env base) u s = some (move s (base+109) 1 (s.mem.word (s.reg 4+128) 8 0),⟨s.rip,s.reg 4+128,8,false,[s.mem.word (s.reg 4+128) 8 0]⟩) := by
  have h := decoded_at base 101 8 {mn := .s .mov,ops := [.r 1 64,.mem {base := some 4,disp := 128,size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base+101) = some ({mn := .s .mov,ops := [.r 1 64,.mem {base := some 4,disp := 128,size := 8}]},base+109) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 4+128).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step109 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+109) :
    step (env base) u s = some (tested s (base+112),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 109 3 {mn := .s .test,ops := [.r 1 64,.r 1 64]} (by decide) (by decide +kernel)
  change (env base).code (base+109) = some ({mn := .s .test,ops := [.r 1 64,.r 1 64]},base+112) at h
  rw [step,pc,h,← pc]
  change (some (⟨setAll s.reg [(16,0),(19,0),(17,W.ofBool (s.reg 1 &&& s.reg 1=0)),
    (18,W.ext (s.reg 1 &&& s.reg 1) 63 1)],s.mem,_⟩,_) : Option (State × Event)) = _
  simp only [BitVec.and_self]
  rfl

private theorem step112 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+112) (cc : s.reg 17 = 0) :
    step (env base) u s = some ({s with rip := base+118},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 112 6 {mn := .s (.jcc .e),ops := [.rel 182]} (by decide) (by decide +kernel)
  change (env base).code (base+112) = some ({mn := .s (.jcc .e),ops := [.rel 182]},base+118) at h
  rw [step,pc,h,← pc]
  change some ({s with rip := if s.reg 17 = 0 then base+118 else base+118+182},_) = _
  rw [cc]
  rfl

private theorem step118 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+118) :
    step (env base) u s = some (shifted s (base+122) (u 19),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 118 4 {mn := .s .shl,ops := [.r 0 64,.imm 3]} (by decide) (by decide +kernel)
  change (env base).code (base+118) = some ({mn := .s .shl,ops := [.r 0 64,.imm 3]},base+122) at h
  rw [step,pc,h,← pc]
  rfl

private theorem step122 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+122) :
    step (env base) u s = some (move s (base+127) 7 (s.mem.word (s.reg 4+32) 8 0),⟨s.rip,s.reg 4+32,8,false,[s.mem.word (s.reg 4+32) 8 0]⟩) := by
  have h := decoded_at base 122 5 {mn := .s .mov,ops := [.r 7 64,.mem {base := some 4,disp := 32,size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base+122) = some ({mn := .s .mov,ops := [.r 7 64,.mem {base := some 4,disp := 32,size := 8}]},base+127) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 4+32).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step127 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+127) :
    step (env base) u s = some (move s (base+131) 1 (s.reg 5*8+(s.reg 7+0)),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 127 4 {mn := .s .lea,ops := [.r 1 64,.mem {base := some 7,index := some (5,8)}]} (by decide) (by decide +kernel)
  change (env base).code (base+127) = some ({mn := .s .lea,ops := [.r 1 64,.mem {base := some 7,index := some (5,8)}]},base+131) at h
  rw [step,pc,h,← pc]
  rfl


def requested (s : State) : W := s.mem.word (s.reg 4+128) 8 0
def amount (s : State) : W := s.mem.word (s.reg 4+48) 8 0-s.reg 5
def pointer (s : State) : W := s.mem.word (s.reg 4+32) 8 0
def output (base : W) (s : State) (v : W) : State :=
  {reg := setAll s.reg [(0,amount s <<< (3 : Nat)),(1,s.reg 5*8+(pointer s+0)),(7,pointer s),
    (16,W.ext (amount s) 61 1),(17,W.ofBool (amount s <<< (3 : Nat)=0)),
    (18,W.ext (amount s <<< (3 : Nat)) 63 1),(19,v)],mem := s.mem,rip := base+131}
def raw (base : W) (s : State) (v : W) : State :=
  let s1 := move s (base+88) 0 (s.mem.word (s.reg 4+48) 8 0)
  let s2 := subtract s1 (base+91)
  let s3 := compareState s2 (base+99) 64 (s2.reg 0) (s2.mem.word (s2.reg 4+128) 8 0)
  let s4 := {s3 with rip := base+101}
  let s5 := move s4 (base+109) 1 (s4.mem.word (s4.reg 4+128) 8 0)
  let s6 := tested s5 (base+112)
  let s7 := {s6 with rip := base+118}
  let s8 := shifted s7 (base+122) v
  let s9 := move s8 (base+127) 7 (s8.mem.word (s8.reg 4+32) 8 0)
  move s9 (base+131) 1 (s9.reg 5*8+(s9.reg 7+0))

private theorem raw_exact (base : W) (s : State) (v : W) : raw base s v = output base s v := by
  simp only [raw,move,subtract,compareState,tested,shifted,setAll,Nat.reduceEqDiff,↓reduceIte,trunc]
  unfold output amount pointer
  congr 1
  funext l
  by_cases h : l ∈ [0,1,7,16,17,18,19]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
    simp only [setAll]
    simp_all only [↓reduceIte]

def Access (s : State) (e : Event) : Prop := e.isStore = false ∧
  (e.size = 0 ∨ e.size = 8 ∧ e.addr ∈ [s.reg 4+48,s.reg 4+128,s.reg 4+32])

private theorem run (base : W) (s : State) (u : Nat → Loc → W)
    (pc : s.rip = base+83) (accepted : amount s = requested s) (nonzero : requested s ≠ 0) :
    ∃ es, Isa.Core.run (env base) 10 u s = some (output base s (u 7 19),es) ∧
      ∀ e ∈ es, Access s e := by
  let s1 := move s (base+88) 0 (s.mem.word (s.reg 4+48) 8 0)
  let s2 := subtract s1 (base+91)
  let s3 := compareState s2 (base+99) 64 (s2.reg 0) (s2.mem.word (s2.reg 4+128) 8 0)
  let s4 := {s3 with rip := base+101}
  let s5 := move s4 (base+109) 1 (s4.mem.word (s4.reg 4+128) 8 0)
  let s6 := tested s5 (base+112)
  let s7 := {s6 with rip := base+118}
  let s8 := shifted s7 (base+122) (u 7 19)
  let s9 := move s8 (base+127) 7 (s8.mem.word (s8.reg 4+32) 8 0)
  let s10 := move s9 (base+131) 1 (s9.reg 5*8+(s9.reg 7+0))
  have cc1 : s3.reg 17 ≠ 0 := by
    change W.ofBool (W.ext (amount s-requested s) 0 64=0) ≠ 0
    rw [accepted,BitVec.sub_self]
    decide
  have cc2 : s6.reg 17 = 0 := by
    change W.ofBool (requested s=0) = 0
    simp only [W.ofBool,nonzero,decide_false]
    rfl
  have h0 := step83 base s (u 0) pc
  have h1 := step88 base s1 (u 1) rfl
  have h2 := step91 base s2 (u 2) rfl
  have h3 := step99 base s3 (u 3) rfl cc1
  have h4 := step101 base s4 (u 4) rfl
  have h5 := step109 base s5 (u 5) rfl
  have h6 := step112 base s6 (u 6) rfl cc2
  have h7 := step118 base s7 (u 7) rfl
  have h8 := step122 base s8 (u 8) rfl
  have h9 := step127 base s9 (u 9) rfl
  dsimp only [s1,s2,s3,s4,s5,s6,s7,s8,s9] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  have ran : Isa.Core.run (env base) 10 u s = some (s10,
    [⟨s.rip,s.reg 4+48,8,false,[s.mem.word (s.reg 4+48) 8 0]⟩,
     ⟨base+88,0,0,false,[]⟩,⟨base+91,s.reg 4+128,8,false,[]⟩,
     ⟨base+99,0,0,false,[]⟩,⟨base+101,s.reg 4+128,8,false,[requested s]⟩,
     ⟨base+109,0,0,false,[]⟩,⟨base+112,0,0,false,[]⟩,⟨base+118,0,0,false,[]⟩,
     ⟨base+122,s.reg 4+32,8,false,[pointer s]⟩,⟨base+127,0,0,false,[]⟩]) := by
    simp only [Isa.Core.run,Nat.reduceAdd,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
    rfl
  have exactState : s10 = output base s (u 7 19) := raw_exact base s (u 7 19)
  rw [exactState] at ran
  refine ⟨_,ran,?_⟩
  intro e he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Access]

theorem result (base : W) (s : State) (u : Nat → Loc → W)
    (image : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base+83)
    (accepted : amount s = requested s) (nonzero : requested s ≠ 0) :
    ∃ es, runM X86.fetch Observer.standard 10 u s = some (output base s (u 7 19),es) ∧
      ∀ e ∈ es, Access s e ∧ (ProcessorRun.image bs).Runs base e := by
  obtain ⟨es,ran,safe⟩ := run base s u pc accepted nonzero
  have inside := ProcessorRun.run_inside bs base Observer.standard 10 u s _ es ran
  have fetched := ProcessorRun.run_loaded bs base Observer.standard 10 u s _ es image ran (by
    intro e he store
    have no := (safe e he).1
    simp [store] at no)
  exact ⟨es,fetched,fun e he => ⟨safe e he,inside e he⟩⟩


-- A zero request branches directly to the shared return, before any source load.
def zeroOutput (base : W) (s : State) : State :=
  {s with reg := setAll s.reg [(0,0),(1,0),(16,0),(19,0),(17,1),(18,0)],rip := base+300}

private theorem step112_zero (base : W) (s : State) (u : Loc → W)
    (pc : s.rip = base+112) (cc : s.reg 17 ≠ 0) :
    step (env base) u s = some ({s with rip := base+300},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 112 6 {mn := .s (.jcc .e),ops := [.rel 182]} (by decide) (by decide +kernel)
  change (env base).code (base+112) = some ({mn := .s (.jcc .e),ops := [.rel 182]},base+118) at h
  rw [step,pc,h,← pc]
  change some ({s with rip := if s.reg 17 = 0 then base+118 else base+118+182},_) = _
  rw [ite_eq_right cc,show base+118+182=base+300 by bv_omega]
  rfl

private theorem zero_run (base : W) (s : State) (u : Nat → Loc → W)
    (pc : s.rip = base+83) (accepted : amount s = requested s) (zero : requested s = 0) :
    ∃ es, Isa.Core.run (env base) 7 u s = some (zeroOutput base s,es) ∧
      ∀ e ∈ es, Access s e := by
  let s1 := move s (base+88) 0 (s.mem.word (s.reg 4+48) 8 0)
  let s2 := subtract s1 (base+91)
  let s3 := compareState s2 (base+99) 64 (s2.reg 0) (s2.mem.word (s2.reg 4+128) 8 0)
  let s4 := {s3 with rip := base+101}
  let s5 := move s4 (base+109) 1 (s4.mem.word (s4.reg 4+128) 8 0)
  let s6 := tested s5 (base+112)
  let s7 := {s6 with rip := base+300}
  have cc1 : s3.reg 17 ≠ 0 := by
    change W.ofBool (W.ext (amount s-requested s) 0 64=0) ≠ 0
    rw [accepted,BitVec.sub_self]
    decide
  have cc2 : s6.reg 17 ≠ 0 := by
    change W.ofBool (requested s=0) ≠ 0
    rw [zero]
    decide
  have h0 := step83 base s (u 0) pc
  have h1 := step88 base s1 (u 1) rfl
  have h2 := step91 base s2 (u 2) rfl
  have h3 := step99 base s3 (u 3) rfl cc1
  have h4 := step101 base s4 (u 4) rfl
  have h5 := step109 base s5 (u 5) rfl
  have h6 := step112_zero base s6 (u 6) rfl cc2
  dsimp only [s1,s2,s3,s4,s5,s6] at h1 h2 h3 h4 h5 h6
  have ran : Isa.Core.run (env base) 7 u s = some (s7,
    [⟨s.rip,s.reg 4+48,8,false,[s.mem.word (s.reg 4+48) 8 0]⟩,
     ⟨base+88,0,0,false,[]⟩,⟨base+91,s.reg 4+128,8,false,[]⟩,
     ⟨base+99,0,0,false,[]⟩,⟨base+101,s.reg 4+128,8,false,[requested s]⟩,
     ⟨base+109,0,0,false,[]⟩,⟨base+112,0,0,false,[]⟩]) := by
    simp only [Isa.Core.run,Nat.reduceAdd,h0,h1,h2,h3,h4,h5,h6]
    rfl
  have value : amount s = 0 := accepted.trans zero
  have state : s7 = zeroOutput base s := by
    dsimp only [s7,s6,s5,s4,s3,s2,s1,tested,move,subtract,compareState]
    simp only [setAll,Nat.reduceEqDiff,↓reduceIte,trunc]
    change ({reg := _,mem := s.mem,rip := base+300} : State) = _
    unfold zeroOutput
    congr 1
    funext l
    have q : s.mem.word (s.reg 4+128) 8 0 = 0 := zero
    have a : s.mem.word (s.reg 4+48) 8 0-s.reg 5 = 0 := value
    simp only [q,a]
    by_cases h : l ∈ [0,1,16,17,18,19]
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
      simp only [setAll]
      simp_all only [↓reduceIte]
  rw [state] at ran
  refine ⟨_,ran,?_⟩
  intro e he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Access]

theorem zero (base : W) (s : State) (u : Nat → Loc → W)
    (image : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base+83)
    (accepted : amount s = requested s) (empty : requested s = 0) :
    ∃ es, runM X86.fetch Observer.standard 7 u s = some (zeroOutput base s,es) ∧
      ∀ e ∈ es, Access s e ∧ (ProcessorRun.image bs).Runs base e := by
  obtain ⟨es,ran,safe⟩ := zero_run base s u pc accepted empty
  have inside := ProcessorRun.run_inside bs base Observer.standard 7 u s _ es ran
  have fetched := ProcessorRun.run_loaded bs base Observer.standard 7 u s _ es image ran (by
    intro e he store
    have no := (safe e he).1
    simp [store] at no)
  exact ⟨es,fetched,fun e he => ⟨safe e he,inside e he⟩⟩

#print axioms result
#print axioms zero
end ProcessorCloneResume
