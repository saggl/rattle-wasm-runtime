-- SPDX-License-Identifier: Apache-2.0
import ProcessorConstantSpec
open Isa Isa.Core Isa.X86
open ProcessorRun (move compareState)
namespace ProcessorConstant
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option Elab.async false
-- INPUTS
private theorem trunc (v : W) : W.ext v 0 64 = v := by
  simp [W.ext,Nat.mod_eq_of_lt v.isLt]

def env (base : W) : Env := (ProcessorRun.codeEnv bs base).seenBy Observer.standard
private theorem decoded_at (base : W) (offset len : Nat) (i : Instr)
    (small : offset < 2^64) (dec : decode (bs.drop offset) = some (i,len)) :
    (env base).code (base + BitVec.ofNat 64 offset) =
      some (i.seenBy Observer.standard, base + BitVec.ofNat 64 (offset+len)) :=
  ProcessorRun.code_at bs base Observer.standard offset len i small dec

def pushState (s : State) (nx v : W) : State :=
  {reg := setAll s.reg [(4,s.reg 4-8)], mem := s.mem.write (s.reg 4-8) 8 [v], rip := nx}
def popState (s : State) (nx : W) : State :=
  {s with reg := setAll s.reg [(4,s.reg 4+8),(3,s.mem.word (s.reg 4) 8 0)], rip := nx}
def arithmetic (s : State) (nx : W) (dst : Loc) (a b : W) (subtract : Bool) : State :=
  let value := if subtract then a-b else a+b
  {s with
    reg := setAll s.reg [(dst,value),
      (16,Op.eval (if subtract then .borrow 64 else .carry 64) a b 0),
      (19,Op.eval (if subtract then .ovfSub 64 else .ovfAdd 64) a b 0),
      (17,W.ofBool (value = 0)),(18,W.ext value 63 1)]
    rip := nx}
def testState (s : State) (nx : W) : State :=
  {s with
    reg := setAll s.reg [(16,0),(19,0),(17,W.ofBool (s.reg 6 = 0)),(18,W.ext (s.reg 6) 63 1)]
    rip := nx}
def shiftState (s : State) (nx overflow : W) : State :=
  {s with
    reg := setAll s.reg [(10,s.reg 10 <<< 7),(16,W.ext (s.reg 10) 57 1),
      (17,W.ofBool (s.reg 10 <<< 7 = 0)),(18,W.ext (s.reg 10 <<< 7) 63 1),(19,overflow)]
    rip := nx}

theorem step0 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+0) :
    step (env base) u s = some (pushState s (base+1) (s.reg 3),⟨s.rip,s.reg 4-8,8,true,[]⟩) := by
  have h := decoded_at base 0 1 {mn := .s .push, ops := [.r 3 64]} (by decide) (by decide +kernel)
  change (env base).code (base+0) = some ({mn := .s .push, ops := [.r 3 64]},base+1) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4-8).toNat % 1 == 0) && true then some (pushState s (base+1) (s.reg 3),⟨s.rip,s.reg 4-8,8,true,[]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

theorem step1 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+1) :
    step (env base) u s = some (arithmetic s (base+5) 4 (s.reg 4) 16 true,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 1 4 {mn := .s .sub, ops := [.r 4 64, .imm 16]} (by decide) (by decide +kernel)
  change (env base).code (base+1) = some ({mn := .s .sub, ops := [.r 4 64, .imm 16]},base+5) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step5 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+5) :
    step (env base) u s = some (compareState s (base+8) 64 (s.reg 4) (s.reg 15),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 5 3 {mn := .s .cmp, ops := [.r 4 64, .r 15 64]} (by decide) (by decide +kernel)
  change (env base).code (base+5) = some ({mn := .s .cmp, ops := [.r 4 64, .r 15 64]},base+8) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (⟨setAll s.reg [(16,Op.eval (.borrow 64) (s.reg 4) (s.reg 15) 0),
    (19,Op.eval (.ovfSub 64) (s.reg 4) (s.reg 15) 0),(17,W.ofBool ((s.reg 4)-(s.reg 15)=0)),
    (18,W.ext ((s.reg 4)-(s.reg 15)) 63 1)],s.mem,_⟩,_) : Option (State × Event)) = _
  simp only [compareState,trunc]
  rfl

theorem step8 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+8) :
    step (env base) u s = some ({s with rip := if s.reg 18 ≠ s.reg 19 then base+71712 else base+14},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 8 6 {mn := .s (.jcc .l), ops := [.rel 71698]} (by decide) (by decide +kernel)
  change (env base).code (base+8) = some ({mn := .s (.jcc .l), ops := [.rel 71698]},base+14) at h
  rw [step,pc,h]
  rw [← pc]
  change some ({s with rip := if s.reg 18 ^^^ s.reg 19 = 0 then base+14 else base+14+71698},_) = _
  by_cases h : s.reg 18 = s.reg 19 <;> simp [h,BitVec.xor_eq_zero_iff,BitVec.add_assoc] <;> rfl

theorem step14 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+14) :
    step (env base) u s = some (testState s (base+17),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 14 3 {mn := .s .test, ops := [.r 6 64,.r 6 64]} (by decide) (by decide +kernel)
  change (env base).code (base+14) = some ({mn := .s .test, ops := [.r 6 64,.r 6 64]},base+17) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (⟨setAll s.reg [(16,0),(19,0),(17,W.ofBool (s.reg 6 &&& s.reg 6 = 0)),
    (18,W.ext (s.reg 6 &&& s.reg 6) 63 1)],s.mem,_⟩,_) : Option (State × Event)) = _
  simp only [BitVec.and_self]
  rfl

theorem step17 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+17) :
    step (env base) u s = some ({s with rip := if s.reg 17 ≠ 0 then base+29 else base+19},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 17 2 {mn := .s (.jcc .e), ops := [.rel 10]} (by decide) (by decide +kernel)
  change (env base).code (base+17) = some ({mn := .s (.jcc .e), ops := [.rel 10]},base+19) at h
  rw [step,pc,h]
  rw [← pc]
  change some ({s with rip := if s.reg 17 = 0 then base+19 else base+19+10},_) = _
  by_cases h : s.reg 17 = 0 <;> simp [h,BitVec.add_assoc] <;> rfl

theorem step19 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+19) :
    step (env base) u s = some (move s (base+23) 1 (s.reg 7+(1)),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 19 4 {mn := .s .lea, ops := [.r 1 64,.mem {base := some 7,disp := (1)}]} (by decide) (by decide +kernel)
  change (env base).code (base+19) = some ({mn := .s .lea, ops := [.r 1 64,.mem {base := some 7,disp := (1)}]},base+23) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step23 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+23) :
    step (env base) u s = some (move s (base+27) 6 (s.reg 6+(-1)),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 23 4 {mn := .s .lea, ops := [.r 6 64,.mem {base := some 6,disp := (-1)}]} (by decide) (by decide +kernel)
  change (env base).code (base+23) = some ({mn := .s .lea, ops := [.r 6 64,.mem {base := some 6,disp := (-1)}]},base+27) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step27 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+27) :
    step (env base) u s = some ({s with rip := base+37},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 27 2 {mn := .s .jmp, ops := [.rel 8]} (by decide) (by decide +kernel)
  change (env base).code (base+27) = some ({mn := .s .jmp, ops := [.rel 8]},base+29) at h
  rw [step,pc,h]
  rw [← pc]
  change (some ({s with rip := base+29+8},⟨s.rip,0,0,false,[]⟩) : Option (State × Event)) = _
  simp [BitVec.add_assoc]

theorem step29 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+29) :
    step (env base) u s = some (ProcessorRun.zeroState s (base+31),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 29 2 {mn := .s .xor, ops := [.r 0 32,.r 0 32]} (by decide) (by decide +kernel)
  change (env base).code (base+29) = some ({mn := .s .xor, ops := [.r 0 32,.r 0 32]},base+31) at h
  exact ProcessorRun.xor0 (env base) s u (base+31) (by simpa only [pc] using h)

theorem step31 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+31) :
    step (env base) u s = some (arithmetic s (base+35) 4 (s.reg 4) 16 false,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 31 4 {mn := .s .add, ops := [.r 4 64, .imm 16]} (by decide) (by decide +kernel)
  change (env base).code (base+31) = some ({mn := .s .add, ops := [.r 4 64, .imm 16]},base+35) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step35 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+35) :
    step (env base) u s = some (popState s (base+36),⟨s.rip,s.reg 4,8,false,[s.mem.word (s.reg 4) 8 0]⟩) := by
  have h := decoded_at base 35 1 {mn := .s .pop, ops := [.r 3 64]} (by decide) (by decide +kernel)
  change (env base).code (base+35) = some ({mn := .s .pop, ops := [.r 3 64]},base+36) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4).toNat % 1 == 0) && true then some (popState s (base+36),⟨s.rip,s.reg 4,8,false,[s.mem.word (s.reg 4) 8 0]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

theorem step36 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+36) :
    step (env base) u s = some (ProcessorRun.retState s,⟨s.rip,s.reg 4,8,false,[]⟩) := by
  have h := decoded_at base 36 1 {mn := .s .ret} (by decide) (by decide +kernel)
  change (env base).code (base+36) = some ({mn := .s .ret},base+37) at h
  exact ProcessorRun.ret (env base) s u (base+37) (by simpa only [pc] using h)

theorem step37 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+37) :
    step (env base) u s = some (move s (base+40) 3 ((s.mem (s.reg 7)).setWidth 64),⟨s.rip,s.reg 7,1,false,[((s.mem (s.reg 7)).setWidth 64)]⟩) := by
  have h := decoded_at base 37 3 {mn := .s .movzx, ops := [.r 3 32,.mem {base := some 7,size := 1}]} (by decide) (by decide +kernel)
  change (env base).code (base+37) = some ({mn := .s .movzx, ops := [.r 3 32,.mem {base := some 7,size := 1}]},base+40) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 7+0).toNat % 1 == 0) && true then
    some (move s (base+40) 3 (W.ext (s.mem.word (s.reg 7+0) 1 0) 0 32),
      ⟨s.rip,s.reg 7+0,1,false,[s.mem.word (s.reg 7+0) 1 0]⟩) else none : Option (State × Event)) = _
  have byteBound := (s.mem (s.reg 7)).isLt
  have small : (s.mem (s.reg 7)).toNat < 2^32 := by omega
  have wide : (s.mem (s.reg 7)).toNat < 2^64 := by omega
  simp [Nat.mod_one,W.ext,Mem.word,Mem.readNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt wide]

theorem step40 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+40) :
    step (env base) u s = some (compareState s (base+44) 64 (s.reg 3) 64,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 40 4 {mn := .s .cmp, ops := [.r 3 64, .imm 64]} (by decide) (by decide +kernel)
  change (env base).code (base+40) = some ({mn := .s .cmp, ops := [.r 3 64, .imm 64]},base+44) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (⟨setAll s.reg [(16,Op.eval (.borrow 64) (s.reg 3) (64) 0),
    (19,Op.eval (.ovfSub 64) (s.reg 3) (64) 0),(17,W.ofBool ((s.reg 3)-(64)=0)),
    (18,W.ext ((s.reg 3)-(64)) 63 1)],s.mem,_⟩,_) : Option (State × Event)) = _
  simp only [compareState,trunc]
  rfl

theorem step44 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+44) :
    step (env base) u s = some ({s with rip := if s.reg 16 = 0 then base+55 else base+46},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 44 2 {mn := .s (.jcc .ae), ops := [.rel 9]} (by decide) (by decide +kernel)
  change (env base).code (base+44) = some ({mn := .s (.jcc .ae), ops := [.rel 9]},base+46) at h
  rw [step,pc,h]
  rw [← pc]
  change some ({s with rip := if W.ofBool (s.reg 16 = 0) = 0 then base+46 else base+46+9},_) = _
  by_cases h : s.reg 16 = 0 <;> simp [h,W.ofBool,BitVec.add_assoc] <;> rfl

theorem step46 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+46) :
    step (env base) u s = some (move s (base+49) 0 (s.reg 3),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 46 3 {mn := .s .mov,ops := [.r 0 64,.r 3 64]} (by decide) (by decide +kernel)
  change (env base).code (base+46) = some ({mn := .s .mov,ops := [.r 0 64,.r 3 64]},base+49) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step49 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+49) :
    step (env base) u s = some (arithmetic s (base+53) 4 (s.reg 4) 16 false,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 49 4 {mn := .s .add, ops := [.r 4 64, .imm 16]} (by decide) (by decide +kernel)
  change (env base).code (base+49) = some ({mn := .s .add, ops := [.r 4 64, .imm 16]},base+53) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step53 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+53) :
    step (env base) u s = some (popState s (base+54),⟨s.rip,s.reg 4,8,false,[s.mem.word (s.reg 4) 8 0]⟩) := by
  have h := decoded_at base 53 1 {mn := .s .pop, ops := [.r 3 64]} (by decide) (by decide +kernel)
  change (env base).code (base+53) = some ({mn := .s .pop, ops := [.r 3 64]},base+54) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4).toNat % 1 == 0) && true then some (popState s (base+54),⟨s.rip,s.reg 4,8,false,[s.mem.word (s.reg 4) 8 0]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

theorem step54 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+54) :
    step (env base) u s = some (ProcessorRun.retState s,⟨s.rip,s.reg 4,8,false,[]⟩) := by
  have h := decoded_at base 54 1 {mn := .s .ret} (by decide) (by decide +kernel)
  change (env base).code (base+54) = some ({mn := .s .ret},base+55) at h
  exact ProcessorRun.ret (env base) s u (base+55) (by simpa only [pc] using h)

theorem step55 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+55) :
    step (env base) u s = some (compareState s (base+62) 64 (s.reg 3) 128,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 55 7 {mn := .s .cmp, ops := [.r 3 64, .imm 128]} (by decide) (by decide +kernel)
  change (env base).code (base+55) = some ({mn := .s .cmp, ops := [.r 3 64, .imm 128]},base+62) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (⟨setAll s.reg [(16,Op.eval (.borrow 64) (s.reg 3) (128) 0),
    (19,Op.eval (.ovfSub 64) (s.reg 3) (128) 0),(17,W.ofBool ((s.reg 3)-(128)=0)),
    (18,W.ext ((s.reg 3)-(128)) 63 1)],s.mem,_⟩,_) : Option (State × Event)) = _
  simp only [compareState,trunc]
  rfl

theorem step62 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+62) :
    step (env base) u s = some ({s with rip := if s.reg 16 = 0 then base+77 else base+64},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 62 2 {mn := .s (.jcc .ae), ops := [.rel 13]} (by decide) (by decide +kernel)
  change (env base).code (base+62) = some ({mn := .s (.jcc .ae), ops := [.rel 13]},base+64) at h
  rw [step,pc,h]
  rw [← pc]
  change some ({s with rip := if W.ofBool (s.reg 16 = 0) = 0 then base+64 else base+64+13},_) = _
  by_cases h : s.reg 16 = 0 <;> simp [h,W.ofBool,BitVec.add_assoc] <;> rfl

theorem step64 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+64) :
    step (env base) u s = some (move s (base+68) 2 (s.reg 3+(-128)),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 64 4 {mn := .s .lea, ops := [.r 2 64,.mem {base := some 3,disp := (-128)}]} (by decide) (by decide +kernel)
  change (env base).code (base+64) = some ({mn := .s .lea, ops := [.r 2 64,.mem {base := some 3,disp := (-128)}]},base+68) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step68 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+68) :
    step (env base) u s = some (move s (base+71) 0 (s.reg 2),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 68 3 {mn := .s .mov,ops := [.r 0 64,.r 2 64]} (by decide) (by decide +kernel)
  change (env base).code (base+68) = some ({mn := .s .mov,ops := [.r 0 64,.r 2 64]},base+71) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step71 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+71) :
    step (env base) u s = some (arithmetic s (base+75) 4 (s.reg 4) 16 false,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 71 4 {mn := .s .add, ops := [.r 4 64, .imm 16]} (by decide) (by decide +kernel)
  change (env base).code (base+71) = some ({mn := .s .add, ops := [.r 4 64, .imm 16]},base+75) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step75 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+75) :
    step (env base) u s = some (popState s (base+76),⟨s.rip,s.reg 4,8,false,[s.mem.word (s.reg 4) 8 0]⟩) := by
  have h := decoded_at base 75 1 {mn := .s .pop, ops := [.r 3 64]} (by decide) (by decide +kernel)
  change (env base).code (base+75) = some ({mn := .s .pop, ops := [.r 3 64]},base+76) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4).toNat % 1 == 0) && true then some (popState s (base+76),⟨s.rip,s.reg 4,8,false,[s.mem.word (s.reg 4) 8 0]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

theorem step76 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+76) :
    step (env base) u s = some (ProcessorRun.retState s,⟨s.rip,s.reg 4,8,false,[]⟩) := by
  have h := decoded_at base 76 1 {mn := .s .ret} (by decide) (by decide +kernel)
  change (env base).code (base+76) = some ({mn := .s .ret},base+77) at h
  exact ProcessorRun.ret (env base) s u (base+77) (by simpa only [pc] using h)

theorem step77 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+77) :
    step (env base) u s = some (move s (base+80) 7 (s.reg 1),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 77 3 {mn := .s .mov,ops := [.r 7 64,.r 1 64]} (by decide) (by decide +kernel)
  change (env base).code (base+77) = some ({mn := .s .mov,ops := [.r 7 64,.r 1 64]},base+80) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step80 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+80) :
    step (env base) u s = some (pushState s base (base+85),⟨s.rip,s.reg 4-8,8,true,[]⟩) := by
  have h := decoded_at base 80 5 {mn := .s .call, ops := [.rel (-85)]} (by decide) (by decide +kernel)
  change (env base).code (base+80) = some ({mn := .s .call, ops := [.rel (-85)]},base+85) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4-8).toNat % 1 == 0) && true then some (pushState s (base+85+(-85)) (base+85),⟨s.rip,s.reg 4-8,8,true,[]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one,BitVec.add_assoc]

theorem step85 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+85) :
    step (env base) u s = some (move s (base+88) 10 (s.reg 0),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 85 3 {mn := .s .mov,ops := [.r 10 64,.r 0 64]} (by decide) (by decide +kernel)
  change (env base).code (base+85) = some ({mn := .s .mov,ops := [.r 10 64,.r 0 64]},base+88) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step88 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+88) :
    step (env base) u s = some (shiftState s (base+92) (u 19),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 88 4 {mn := .s .shl,ops := [.r 10 64,.imm 7]} (by decide) (by decide +kernel)
  change (env base).code (base+88) = some ({mn := .s .shl,ops := [.r 10 64,.imm 7]},base+92) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step92 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+92) :
    step (env base) u s = some (move s (base+96) 3 (s.reg 3+(-128)),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 92 4 {mn := .s .lea, ops := [.r 3 64,.mem {base := some 3,disp := (-128)}]} (by decide) (by decide +kernel)
  change (env base).code (base+92) = some ({mn := .s .lea, ops := [.r 3 64,.mem {base := some 3,disp := (-128)}]},base+96) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step96 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+96) :
    step (env base) u s = some (arithmetic s (base+99) 10 (s.reg 10) (s.reg 3) false,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 96 3 {mn := .s .add, ops := [.r 10 64, .r 3 64]} (by decide) (by decide +kernel)
  change (env base).code (base+96) = some ({mn := .s .add, ops := [.r 10 64, .r 3 64]},base+99) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step99 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+99) :
    step (env base) u s = some (move s (base+102) 0 (s.reg 10),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 99 3 {mn := .s .mov,ops := [.r 0 64,.r 10 64]} (by decide) (by decide +kernel)
  change (env base).code (base+99) = some ({mn := .s .mov,ops := [.r 0 64,.r 10 64]},base+102) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step102 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+102) :
    step (env base) u s = some (arithmetic s (base+106) 4 (s.reg 4) 16 false,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 102 4 {mn := .s .add, ops := [.r 4 64, .imm 16]} (by decide) (by decide +kernel)
  change (env base).code (base+102) = some ({mn := .s .add, ops := [.r 4 64, .imm 16]},base+106) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step106 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+106) :
    step (env base) u s = some (popState s (base+107),⟨s.rip,s.reg 4,8,false,[s.mem.word (s.reg 4) 8 0]⟩) := by
  have h := decoded_at base 106 1 {mn := .s .pop, ops := [.r 3 64]} (by decide) (by decide +kernel)
  change (env base).code (base+106) = some ({mn := .s .pop, ops := [.r 3 64]},base+107) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4).toNat % 1 == 0) && true then some (popState s (base+107),⟨s.rip,s.reg 4,8,false,[s.mem.word (s.reg 4) 8 0]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

theorem step107 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+107) :
    step (env base) u s = some (ProcessorRun.retState s,⟨s.rip,s.reg 4,8,false,[]⟩) := by
  have h := decoded_at base 107 1 {mn := .s .ret} (by decide) (by decide +kernel)
  change (env base).code (base+107) = some ({mn := .s .ret},base+108) at h
  exact ProcessorRun.ret (env base) s u (base+108) (by simpa only [pc] using h)

end ProcessorConstant
