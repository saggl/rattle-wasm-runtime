-- SPDX-License-Identifier: Apache-2.0
import ProcessorDecoder
import RuntimeLeb128
open Isa Isa.Core Isa.X86
open ProcessorRun (move compareState)
open ProcessorDecoder (pushState popState arithmetic testState)
namespace ProcessorLeb128
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option Elab.async false
private theorem trunc (v : W) : W.ext v 0 64 = v := by
  simp [W.ext,Nat.mod_eq_of_lt v.isLt]
-- INPUTS
def env (base : W) : Env := (ProcessorRun.codeEnv bs base).seenBy Observer.standard
private theorem decoded_at (base : W) (offset len : Nat) (i : Instr)
    (small : offset < 2^64) (dec : decode (bs.drop offset) = some (i,len)) :
    (env base).code (base + BitVec.ofNat 64 offset) =
      some (i.seenBy Observer.standard, base + BitVec.ofNat 64 (offset+len)) :=
  ProcessorRun.code_at bs base Observer.standard offset len i small dec

def arithmetic32 (s : State) (nx : W) (dst : Loc) (a b : W) (subtract : Bool) : State :=
  let value := if subtract then a-b else a+b
  {s with reg := setAll s.reg [(dst,W.ext value 0 32),
    (16,Op.eval (if subtract then .borrow 32 else .carry 32) a b 0),
    (19,Op.eval (if subtract then .ovfSub 32 else .ovfAdd 32) a b 0),
    (17,W.ofBool (W.ext value 0 32 = 0)),(18,W.ext value 31 1)], rip := nx}
def shrState (s : State) (nx overflow : W) : State :=
  {s with reg := setAll s.reg [(2,s.reg 2 >>> 7),(16,W.ext (s.reg 2) 6 1),
    (17,W.ofBool (s.reg 2 >>> 7 = 0)),(18,W.ext (s.reg 2 >>> 7) 63 1),(19,overflow)], rip := nx}
def shlState (s : State) (nx overflow : W) : State :=
  let x := W.ext (s.reg 2) 0 32
  {s with reg := setAll s.reg [(2,W.ext (x <<< 7) 0 32),(16,W.ext x 25 1),
    (17,W.ofBool (W.ext (x <<< 7) 0 32 = 0)),(18,W.ext (x <<< 7) 31 1),(19,overflow)], rip := nx}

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
    step (env base) u s = some ({s with rip := if s.reg 18 ≠ s.reg 19 then base+111472 else base+14},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 8 6 {mn := .s (.jcc .l), ops := [.rel 111458]} (by decide) (by decide +kernel)
  change (env base).code (base+8) = some ({mn := .s (.jcc .l), ops := [.rel 111458]},base+14) at h
  rw [step,pc,h]
  rw [← pc]
  change some ({s with rip := if s.reg 18 ^^^ s.reg 19 = 0 then base+14 else base+14+111458},_) = _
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
    step (env base) u s = some (compareState s (base+46) 32 (W.ext (s.reg 3) 0 32) 128,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 40 6 {mn := .s .cmp, ops := [.r 3 32,.imm 128]} (by decide) (by decide +kernel)
  change (env base).code (base+40) = some ({mn := .s .cmp, ops := [.r 3 32,.imm 128]},base+46) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step46 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+46) :
    step (env base) u s = some ({s with rip := if s.reg 16 = 0 then base+80 else base+48},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 46 2 {mn := .s (.jcc .ae), ops := [.rel 32]} (by decide) (by decide +kernel)
  change (env base).code (base+46) = some ({mn := .s (.jcc .ae), ops := [.rel 32]},base+48) at h
  rw [step,pc,h]
  rw [← pc]
  change some ({s with rip := if W.ofBool (s.reg 16 = 0) = 0 then base+48 else base+48+32},_) = _
  by_cases h : s.reg 16 = 0 <;> simp [h,W.ofBool,BitVec.add_assoc] <;> rfl

theorem step48 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+48) :
    step (env base) u s = some (compareState s (base+51) 64 (s.reg 3) (s.reg 2),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 48 3 {mn := .s .cmp, ops := [.r 3 64, .r 2 64]} (by decide) (by decide +kernel)
  change (env base).code (base+48) = some ({mn := .s .cmp, ops := [.r 3 64, .r 2 64]},base+51) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (⟨setAll s.reg [(16,Op.eval (.borrow 64) (s.reg 3) (s.reg 2) 0),
    (19,Op.eval (.ovfSub 64) (s.reg 3) (s.reg 2) 0),(17,W.ofBool ((s.reg 3)-(s.reg 2)=0)),
    (18,W.ext ((s.reg 3)-(s.reg 2)) 63 1)],s.mem,_⟩,_) : Option (State × Event)) = _
  simp only [compareState,trunc]
  rfl

theorem step51 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+51) :
    step (env base) u s = some ({s with rip := if s.reg 16 ≠ 0 then base+61 else base+53},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 51 2 {mn := .s (.jcc .b),ops := [.rel 8]} (by decide) (by decide +kernel)
  change (env base).code (base+51) = some ({mn := .s (.jcc .b),ops := [.rel 8]},base+53) at h
  rw [step,pc,h]
  rw [← pc]
  change some ({s with rip := if s.reg 16 = 0 then base+53 else base+53+8},_) = _
  by_cases h : s.reg 16 = 0 <;> simp [h,BitVec.add_assoc] <;> rfl

theorem step53 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+53) :
    step (env base) u s = some (ProcessorRun.zeroState s (base+55),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 53 2 {mn := .s .xor, ops := [.r 0 32,.r 0 32]} (by decide) (by decide +kernel)
  change (env base).code (base+53) = some ({mn := .s .xor, ops := [.r 0 32,.r 0 32]},base+55) at h
  exact ProcessorRun.xor0 (env base) s u (base+55) (by simpa only [pc] using h)

theorem step55 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+55) :
    step (env base) u s = some (arithmetic s (base+59) 4 (s.reg 4) 16 false,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 55 4 {mn := .s .add, ops := [.r 4 64, .imm 16]} (by decide) (by decide +kernel)
  change (env base).code (base+55) = some ({mn := .s .add, ops := [.r 4 64, .imm 16]},base+59) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step59 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+59) :
    step (env base) u s = some (popState s (base+60),⟨s.rip,s.reg 4,8,false,[s.mem.word (s.reg 4) 8 0]⟩) := by
  have h := decoded_at base 59 1 {mn := .s .pop, ops := [.r 3 64]} (by decide) (by decide +kernel)
  change (env base).code (base+59) = some ({mn := .s .pop, ops := [.r 3 64]},base+60) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4).toNat % 1 == 0) && true then some (popState s (base+60),⟨s.rip,s.reg 4,8,false,[s.mem.word (s.reg 4) 8 0]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

theorem step60 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+60) :
    step (env base) u s = some (ProcessorRun.retState s,⟨s.rip,s.reg 4,8,false,[]⟩) := by
  have h := decoded_at base 60 1 {mn := .s .ret} (by decide) (by decide +kernel)
  change (env base).code (base+60) = some ({mn := .s .ret},base+61) at h
  exact ProcessorRun.ret (env base) s u (base+61) (by simpa only [pc] using h)

theorem step61 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+61) :
    step (env base) u s = some (move s (base+66) 0 1,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 61 5 {mn := .s .mov,ops := [.r 0 32,.imm 1]} (by decide) (by decide +kernel)
  change (env base).code (base+61) = some ({mn := .s .mov,ops := [.r 0 32,.imm 1]},base+66) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step66 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+66) :
    step (env base) u s = some (move s (base+69) 2 (s.reg 3),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 66 3 {mn := .s .mov,ops := [.r 2 64,.r 3 64]} (by decide) (by decide +kernel)
  change (env base).code (base+66) = some ({mn := .s .mov,ops := [.r 2 64,.r 3 64]},base+69) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step69 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+69) :
    step (env base) u s = some (move s (base+74) 1 1,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 69 5 {mn := .s .mov,ops := [.r 1 32,.imm 1]} (by decide) (by decide +kernel)
  change (env base).code (base+69) = some ({mn := .s .mov,ops := [.r 1 32,.imm 1]},base+74) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step74 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+74) :
    step (env base) u s = some (arithmetic s (base+78) 4 (s.reg 4) 16 false,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 74 4 {mn := .s .add, ops := [.r 4 64, .imm 16]} (by decide) (by decide +kernel)
  change (env base).code (base+74) = some ({mn := .s .add, ops := [.r 4 64, .imm 16]},base+78) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step78 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+78) :
    step (env base) u s = some (popState s (base+79),⟨s.rip,s.reg 4,8,false,[s.mem.word (s.reg 4) 8 0]⟩) := by
  have h := decoded_at base 78 1 {mn := .s .pop, ops := [.r 3 64]} (by decide) (by decide +kernel)
  change (env base).code (base+78) = some ({mn := .s .pop, ops := [.r 3 64]},base+79) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4).toNat % 1 == 0) && true then some (popState s (base+79),⟨s.rip,s.reg 4,8,false,[s.mem.word (s.reg 4) 8 0]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

theorem step79 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+79) :
    step (env base) u s = some (ProcessorRun.retState s,⟨s.rip,s.reg 4,8,false,[]⟩) := by
  have h := decoded_at base 79 1 {mn := .s .ret} (by decide) (by decide +kernel)
  change (env base).code (base+79) = some ({mn := .s .ret},base+80) at h
  exact ProcessorRun.ret (env base) s u (base+80) (by simpa only [pc] using h)

theorem step80 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+80) :
    step (env base) u s = some (compareState s (base+87) 64 (s.reg 2) 128,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 80 7 {mn := .s .cmp, ops := [.r 2 64, .imm 128]} (by decide) (by decide +kernel)
  change (env base).code (base+80) = some ({mn := .s .cmp, ops := [.r 2 64, .imm 128]},base+87) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (⟨setAll s.reg [(16,Op.eval (.borrow 64) (s.reg 2) (128) 0),
    (19,Op.eval (.ovfSub 64) (s.reg 2) (128) 0),(17,W.ofBool ((s.reg 2)-(128)=0)),
    (18,W.ext ((s.reg 2)-(128)) 63 1)],s.mem,_⟩,_) : Option (State × Event)) = _
  simp only [compareState,trunc]
  rfl

theorem step87 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+87) :
    step (env base) u s = some ({s with rip := if s.reg 16 ||| s.reg 17 = 0 then base+97 else base+89},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 87 2 {mn := .s (.jcc .a),ops := [.rel 8]} (by decide) (by decide +kernel)
  change (env base).code (base+87) = some ({mn := .s (.jcc .a),ops := [.rel 8]},base+89) at h
  rw [step,pc,h]
  rw [← pc]
  change some ({s with rip := if W.ofBool (s.reg 16 ||| s.reg 17 = 0) = 0 then base+89 else base+89+8},_) = _
  by_cases h : s.reg 16 ||| s.reg 17 = 0 <;> simp only [h,↓reduceIte,W.ofBool] <;> simp only [BitVec.add_assoc] <;> rfl

theorem step89 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+89) :
    step (env base) u s = some (ProcessorRun.zeroState s (base+91),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 89 2 {mn := .s .xor, ops := [.r 0 32,.r 0 32]} (by decide) (by decide +kernel)
  change (env base).code (base+89) = some ({mn := .s .xor, ops := [.r 0 32,.r 0 32]},base+91) at h
  exact ProcessorRun.xor0 (env base) s u (base+91) (by simpa only [pc] using h)

theorem step91 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+91) :
    step (env base) u s = some (arithmetic s (base+95) 4 (s.reg 4) 16 false,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 91 4 {mn := .s .add, ops := [.r 4 64, .imm 16]} (by decide) (by decide +kernel)
  change (env base).code (base+91) = some ({mn := .s .add, ops := [.r 4 64, .imm 16]},base+95) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step95 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+95) :
    step (env base) u s = some (popState s (base+96),⟨s.rip,s.reg 4,8,false,[s.mem.word (s.reg 4) 8 0]⟩) := by
  have h := decoded_at base 95 1 {mn := .s .pop, ops := [.r 3 64]} (by decide) (by decide +kernel)
  change (env base).code (base+95) = some ({mn := .s .pop, ops := [.r 3 64]},base+96) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4).toNat % 1 == 0) && true then some (popState s (base+96),⟨s.rip,s.reg 4,8,false,[s.mem.word (s.reg 4) 8 0]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

theorem step96 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+96) :
    step (env base) u s = some (ProcessorRun.retState s,⟨s.rip,s.reg 4,8,false,[]⟩) := by
  have h := decoded_at base 96 1 {mn := .s .ret} (by decide) (by decide +kernel)
  change (env base).code (base+96) = some ({mn := .s .ret},base+97) at h
  exact ProcessorRun.ret (env base) s u (base+97) (by simpa only [pc] using h)

theorem step97 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+97) :
    step (env base) u s = some (shrState s (base+101) (u 19),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 97 4 {mn := .s .shr,ops := [.r 2 64,.imm 7]} (by decide) (by decide +kernel)
  change (env base).code (base+97) = some ({mn := .s .shr,ops := [.r 2 64,.imm 7]},base+101) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step101 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+101) :
    step (env base) u s = some (move s (base+104) 7 (s.reg 1),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 101 3 {mn := .s .mov,ops := [.r 7 64,.r 1 64]} (by decide) (by decide +kernel)
  change (env base).code (base+101) = some ({mn := .s .mov,ops := [.r 7 64,.r 1 64]},base+104) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step104 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+104) :
    step (env base) u s = some (pushState s base (base+109),⟨s.rip,s.reg 4-8,8,true,[]⟩) := by
  have h := decoded_at base 104 5 {mn := .s .call, ops := [.rel (-109)]} (by decide) (by decide +kernel)
  change (env base).code (base+104) = some ({mn := .s .call, ops := [.rel (-109)]},base+109) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4-8).toNat % 1 == 0) && true then some (pushState s (base+109+(-109)) (base+109),⟨s.rip,s.reg 4-8,8,true,[]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one,BitVec.add_assoc]

theorem step109 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+109) :
    step (env base) u s = some (move s (base+112) 6 (s.reg 1),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 109 3 {mn := .s .mov,ops := [.r 6 64,.r 1 64]} (by decide) (by decide +kernel)
  change (env base).code (base+109) = some ({mn := .s .mov,ops := [.r 6 64,.r 1 64]},base+112) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step112 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+112) :
    step (env base) u s = some (move s (base+115) 1 (s.reg 2),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 112 3 {mn := .s .mov,ops := [.r 1 64,.r 2 64]} (by decide) (by decide +kernel)
  change (env base).code (base+112) = some ({mn := .s .mov,ops := [.r 1 64,.r 2 64]},base+115) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step115 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+115) :
    step (env base) u s = some (move s (base+118) 2 (s.reg 0),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 115 3 {mn := .s .mov,ops := [.r 2 64,.r 0 64]} (by decide) (by decide +kernel)
  change (env base).code (base+115) = some ({mn := .s .mov,ops := [.r 2 64,.r 0 64]},base+118) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step118 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+118) :
    step (env base) u s = some (compareState s (base+121) 32 (W.ext (s.reg 2) 0 32) 1,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 118 3 {mn := .s .cmp, ops := [.r 2 32,.imm 1]} (by decide) (by decide +kernel)
  change (env base).code (base+118) = some ({mn := .s .cmp, ops := [.r 2 32,.imm 1]},base+121) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step121 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+121) :
    step (env base) u s = some ({s with rip := if s.reg 17 ≠ 0 then base+157 else base+123},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 121 2 {mn := .s (.jcc .e), ops := [.rel 34]} (by decide) (by decide +kernel)
  change (env base).code (base+121) = some ({mn := .s (.jcc .e), ops := [.rel 34]},base+123) at h
  rw [step,pc,h]
  rw [← pc]
  change some ({s with rip := if s.reg 17 = 0 then base+123 else base+123+34},_) = _
  by_cases h : s.reg 17 = 0 <;> simp [h,BitVec.add_assoc] <;> rfl

theorem step123 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+123) :
    step (env base) u s = some (ProcessorRun.zeroState s (base+125),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 123 2 {mn := .s .xor, ops := [.r 0 32,.r 0 32]} (by decide) (by decide +kernel)
  change (env base).code (base+123) = some ({mn := .s .xor, ops := [.r 0 32,.r 0 32]},base+125) at h
  exact ProcessorRun.xor0 (env base) s u (base+125) (by simpa only [pc] using h)

theorem step125 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+125) :
    step (env base) u s = some (arithmetic s (base+129) 4 (s.reg 4) 16 false,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 125 4 {mn := .s .add, ops := [.r 4 64, .imm 16]} (by decide) (by decide +kernel)
  change (env base).code (base+125) = some ({mn := .s .add, ops := [.r 4 64, .imm 16]},base+129) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step129 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+129) :
    step (env base) u s = some (popState s (base+130),⟨s.rip,s.reg 4,8,false,[s.mem.word (s.reg 4) 8 0]⟩) := by
  have h := decoded_at base 129 1 {mn := .s .pop, ops := [.r 3 64]} (by decide) (by decide +kernel)
  change (env base).code (base+129) = some ({mn := .s .pop, ops := [.r 3 64]},base+130) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4).toNat % 1 == 0) && true then some (popState s (base+130),⟨s.rip,s.reg 4,8,false,[s.mem.word (s.reg 4) 8 0]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

theorem step130 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+130) :
    step (env base) u s = some (ProcessorRun.retState s,⟨s.rip,s.reg 4,8,false,[]⟩) := by
  have h := decoded_at base 130 1 {mn := .s .ret} (by decide) (by decide +kernel)
  change (env base).code (base+130) = some ({mn := .s .ret},base+131) at h
  exact ProcessorRun.ret (env base) s u (base+131) (by simpa only [pc] using h)

theorem step131 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+131) :
    step (env base) u s = some (arithmetic32 s (base+137) 3 (W.ext (s.reg 3) 0 32) 128 true,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 131 6 {mn := .s .sub,ops := [.r 3 32,.imm 128]} (by decide) (by decide +kernel)
  change (env base).code (base+131) = some ({mn := .s .sub,ops := [.r 3 32,.imm 128]},base+137) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step137 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+137) :
    step (env base) u s = some (shlState s (base+140) (u 19),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 137 3 {mn := .s .shl,ops := [.r 2 32,.imm 7]} (by decide) (by decide +kernel)
  change (env base).code (base+137) = some ({mn := .s .shl,ops := [.r 2 32,.imm 7]},base+140) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step140 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+140) :
    step (env base) u s = some (arithmetic32 s (base+142) 2 (W.ext (s.reg 2) 0 32) (W.ext (s.reg 3) 0 32) false,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 140 2 {mn := .s .add,ops := [.r 2 32,.r 3 32]} (by decide) (by decide +kernel)
  change (env base).code (base+140) = some ({mn := .s .add,ops := [.r 2 32,.r 3 32]},base+142) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step142 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+142) :
    step (env base) u s = some (move s (base+146) 1 (s.reg 6+(1)),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 142 4 {mn := .s .lea, ops := [.r 1 64,.mem {base := some 6,disp := (1)}]} (by decide) (by decide +kernel)
  change (env base).code (base+142) = some ({mn := .s .lea, ops := [.r 1 64,.mem {base := some 6,disp := (1)}]},base+146) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step146 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+146) :
    step (env base) u s = some (move s (base+151) 0 1,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 146 5 {mn := .s .mov,ops := [.r 0 32,.imm 1]} (by decide) (by decide +kernel)
  change (env base).code (base+146) = some ({mn := .s .mov,ops := [.r 0 32,.imm 1]},base+151) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step151 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+151) :
    step (env base) u s = some (arithmetic s (base+155) 4 (s.reg 4) 16 false,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 151 4 {mn := .s .add, ops := [.r 4 64, .imm 16]} (by decide) (by decide +kernel)
  change (env base).code (base+151) = some ({mn := .s .add, ops := [.r 4 64, .imm 16]},base+155) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step155 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+155) :
    step (env base) u s = some (popState s (base+156),⟨s.rip,s.reg 4,8,false,[s.mem.word (s.reg 4) 8 0]⟩) := by
  have h := decoded_at base 155 1 {mn := .s .pop, ops := [.r 3 64]} (by decide) (by decide +kernel)
  change (env base).code (base+155) = some ({mn := .s .pop, ops := [.r 3 64]},base+156) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4).toNat % 1 == 0) && true then some (popState s (base+156),⟨s.rip,s.reg 4,8,false,[s.mem.word (s.reg 4) 8 0]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

theorem step156 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+156) :
    step (env base) u s = some (ProcessorRun.retState s,⟨s.rip,s.reg 4,8,false,[]⟩) := by
  have h := decoded_at base 156 1 {mn := .s .ret} (by decide) (by decide +kernel)
  change (env base).code (base+156) = some ({mn := .s .ret},base+157) at h
  exact ProcessorRun.ret (env base) s u (base+157) (by simpa only [pc] using h)

theorem step157 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+157) :
    step (env base) u s = some (move s (base+159) 2 (W.ext (s.reg 1) 0 32),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 157 2 {mn := .s .mov,ops := [.r 2 32,.r 1 32]} (by decide) (by decide +kernel)
  change (env base).code (base+157) = some ({mn := .s .mov,ops := [.r 2 32,.r 1 32]},base+159) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (move s (base+159) 2 (W.ext (W.ext (s.reg 1) 0 32) 0 32),⟨s.rip,0,0,false,[]⟩) : Option (State × Event)) = _
  simp [W.ext]

theorem step159 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+159) :
    step (env base) u s = some ({s with rip := base+131},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 159 2 {mn := .s .jmp, ops := [.rel (-30)]} (by decide) (by decide +kernel)
  change (env base).code (base+159) = some ({mn := .s .jmp, ops := [.rel (-30)]},base+161) at h
  rw [step,pc,h]
  rw [← pc]
  change (some ({s with rip := base+161+(-30)},⟨s.rip,0,0,false,[]⟩) : Option (State × Event)) = _
  simp [BitVec.add_assoc]

end ProcessorLeb128
