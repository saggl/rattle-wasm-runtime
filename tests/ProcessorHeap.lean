-- SPDX-License-Identifier: Apache-2.0
import ProcessorRun
open Isa Isa.Core Isa.X86
open ProcessorRun (move compareState RunWith retState zeroState)
namespace ProcessorHeap
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option Elab.async false
-- INPUTS

def env (base : W) : Env := (ProcessorRun.codeEnv bs base).seenBy Observer.standard
private theorem decoded_at (base : W) (offset len : Nat) (i : Instr)
    (small : offset < 2^64) (dec : decode (bs.drop offset) = some (i,len)) :
    (env base).code (base + BitVec.ofNat 64 offset) =
      some (i.seenBy Observer.standard, base + BitVec.ofNat 64 (offset+len)) :=
  ProcessorRun.code_at bs base Observer.standard offset len i small dec

private theorem trunc (v : W) : W.ext v 0 64 = v := by
  simp [W.ext,Nat.mod_eq_of_lt v.isLt]

def testState (s : State) (nx : W) (a : W) : State :=
  {s with reg := setAll s.reg [(16,0),(19,0),(17,W.ofBool (a = 0)),(18,W.ext a 63 1)], rip := nx}
def store (s : State) (nx a v : W) : State :=
  {s with mem := s.mem.write a 8 [v], rip := nx}
def bump (s : State) (nx a : W) : State :=
  let v := s.mem.word a 8 0
  {s with reg := setAll s.reg [(19,Op.eval (.ovfAdd 64) v 1 0),(17,W.ofBool (v+1=0)),(18,W.ext (v+1) 63 1)]
          mem := s.mem.write a 8 [v+1], rip := nx}
def shiftState (s : State) (nx of : W) : State :=
  let v := s.reg 8 >>> 4
  {s with reg := setAll s.reg [(8,v),(16,W.ext (s.reg 8) 3 1),(17,W.ofBool (v=0)),(18,W.ext v 63 1),(19,of)], rip := nx}

private theorem step0 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+0) :
    step (env base) u s = some (move s (base+3) 9 (s.reg 2),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 0 3 {mn := .s .mov,ops := [.r 9 64,.r 2 64]} (by decide) (by decide +kernel)
  change (env base).code (base+0) = some ({mn := .s .mov,ops := [.r 9 64,.r 2 64]},base+3) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

private theorem step3 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+3) :
    step (env base) u s = some (testState s (base+6) (s.reg 6),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 3 3 {mn := .s .test,ops := [.r 6 64,.r 6 64]} (by decide) (by decide +kernel)
  change (env base).code (base+3) = some ({mn := .s .test,ops := [.r 6 64,.r 6 64]},base+6) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (⟨setAll s.reg [(16,0),(19,0),(17,W.ofBool (s.reg 6 &&& s.reg 6 = 0)),(18,W.ext (s.reg 6 &&& s.reg 6) 63 1)],s.mem,_⟩,_) : Option (State × Event)) = _
  simp only [BitVec.and_self]
  rfl

private theorem step6 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+6) (condition : s.reg 17 = 0) :
    step (env base) u s = some ({s with rip := base+8},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 6 2 {mn := .s (.jcc .e),ops := [.rel (46)]} (by decide) (by decide +kernel)
  change (env base).code (base+6) = some ({mn := .s (.jcc .e),ops := [.rel (46)]},base+8) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (⟨s.reg,s.mem,if s.reg 17 = 0 then base+8 else base+8+(46)⟩,_) : Option (State × Event)) = _
  rw [condition]
  rfl

private theorem step8 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+8) :
    step (env base) u s = some (compareState s (base+15) 64 (s.reg 6) 258048,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 8 7 {mn := .s .cmp,ops := [.r 6 64,.imm 258048]} (by decide) (by decide +kernel)
  change (env base).code (base+8) = some ({mn := .s .cmp,ops := [.r 6 64,.imm 258048]},base+15) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (⟨setAll s.reg [(16, Op.eval (.borrow 64) (s.reg 6) 258048 0), (19,Op.eval (.ovfSub 64) (s.reg 6) 258048 0), (17,W.ofBool (s.reg 6-258048=0)), (18,W.ext (s.reg 6-258048) 63 1)],s.mem,_⟩,_) : Option (State × Event)) = _
  simp only [compareState,trunc]
  rfl

private theorem step15 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+15) (condition : s.reg 16 ||| s.reg 17 ≠ 0) :
    step (env base) u s = some ({s with rip := base+74},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 15 2 {mn := .s (.jcc .be),ops := [.rel (57)]} (by decide) (by decide +kernel)
  change (env base).code (base+15) = some ({mn := .s (.jcc .be),ops := [.rel (57)]},base+17) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (⟨s.reg,s.mem,if s.reg 16 ||| s.reg 17 = 0 then base+17 else base+17+(57)⟩,_) : Option (State × Event)) = _
  rw [ite_eq_right condition]
  simp only [BitVec.add_assoc]
  rfl

private theorem step74 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+74) :
    step (env base) u s = some (compareState s (base+81) 64 (s.reg 9) 4096,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 74 7 {mn := .s .cmp,ops := [.r 9 64,.imm 4096]} (by decide) (by decide +kernel)
  change (env base).code (base+74) = some ({mn := .s .cmp,ops := [.r 9 64,.imm 4096]},base+81) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (⟨setAll s.reg [(16, Op.eval (.borrow 64) (s.reg 9) 4096 0), (19,Op.eval (.ovfSub 64) (s.reg 9) 4096 0), (17,W.ofBool (s.reg 9-4096=0)), (18,W.ext (s.reg 9-4096) 63 1)],s.mem,_⟩,_) : Option (State × Event)) = _
  simp only [compareState,trunc]
  rfl

private theorem step81 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+81) (condition : s.reg 16 ||| s.reg 17 ≠ 0) :
    step (env base) u s = some ({s with rip := base+83},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 81 2 {mn := .s (.jcc .a),ops := [.rel (-66)]} (by decide) (by decide +kernel)
  change (env base).code (base+81) = some ({mn := .s (.jcc .a),ops := [.rel (-66)]},base+83) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (⟨s.reg,s.mem,if W.ofBool (s.reg 16 ||| s.reg 17 = 0) = 0 then base+83 else base+83+(-66)⟩,_) : Option (State × Event)) = _
  have z : W.ofBool (s.reg 16 ||| s.reg 17 = 0) = 0 := by simp only [W.ofBool,condition,decide_false]; rfl
  rw [z]
  rfl

private theorem step83 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+83) :
    step (env base) u s = some (move s (base+86) 0 (s.reg 14),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 83 3 {mn := .s .mov,ops := [.r 0 64,.r 14 64]} (by decide) (by decide +kernel)
  change (env base).code (base+83) = some ({mn := .s .mov,ops := [.r 0 64,.r 14 64]},base+86) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

private theorem step86 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+86) :
    step (env base) u s = some (move s (base+93) 1 (base+268825280),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 86 7 {mn := .s .lea,ops := [.r 1 64,.mem {disp := 0x1005f263,rel := true}]} (by decide) (by decide +kernel)
  change (env base).code (base+86) = some ({mn := .s .lea,ops := [.r 1 64,.mem {disp := 0x1005f263,rel := true}]},base+93) at h
  rw [step,pc,h]
  rw [← pc]
  change some (move s (base+93) 1 (base+93+268825187),_) = _
  simp only [BitVec.add_assoc]
  rfl

private theorem step93 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+93) :
    step (env base) u s = some (move s (base+97) 7 (s.mem.word (s.reg 1+(s.reg 0+0)) 8 0),⟨s.rip,s.reg 1+(s.reg 0+0),8,false,[]⟩) := by
  have h := decoded_at base 93 4 {mn := .s .mov,ops := [.r 7 64,.mem {base := some 0,index := some (1,1),size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base+93) = some ({mn := .s .mov,ops := [.r 7 64,.mem {base := some 0,index := some (1,1),size := 8}]},base+97) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 1+(s.reg 0+0)).toNat % 1 == 0) && true then some (move s (base+97) 7 (s.mem.word (s.reg 1+(s.reg 0+0)) 8 0),⟨s.rip,s.reg 1+(s.reg 0+0),8,false,[]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem step97 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+97) :
    step (env base) u s = some (testState s (base+100) (s.reg 7),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 97 3 {mn := .s .test,ops := [.r 7 64,.r 7 64]} (by decide) (by decide +kernel)
  change (env base).code (base+97) = some ({mn := .s .test,ops := [.r 7 64,.r 7 64]},base+100) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (⟨setAll s.reg [(16,0),(19,0),(17,W.ofBool (s.reg 7 &&& s.reg 7 = 0)),(18,W.ext (s.reg 7 &&& s.reg 7) 63 1)],s.mem,_⟩,_) : Option (State × Event)) = _
  simp only [BitVec.and_self]
  rfl

private theorem step100 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+100) (condition : s.reg 17 = 0) :
    step (env base) u s = some ({s with rip := base+102},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 100 2 {mn := .s (.jcc .e),ops := [.rel (99)]} (by decide) (by decide +kernel)
  change (env base).code (base+100) = some ({mn := .s (.jcc .e),ops := [.rel (99)]},base+102) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (⟨s.reg,s.mem,if s.reg 17 = 0 then base+102 else base+102+(99)⟩,_) : Option (State × Event)) = _
  rw [condition]
  rfl

private theorem step102 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+102) :
    step (env base) u s = some (compareState s (base+106) 64 (s.reg 9) 16,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 102 4 {mn := .s .cmp,ops := [.r 9 64,.imm 16]} (by decide) (by decide +kernel)
  change (env base).code (base+102) = some ({mn := .s .cmp,ops := [.r 9 64,.imm 16]},base+106) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (⟨setAll s.reg [(16, Op.eval (.borrow 64) (s.reg 9) 16 0), (19,Op.eval (.ovfSub 64) (s.reg 9) 16 0), (17,W.ofBool (s.reg 9-16=0)), (18,W.ext (s.reg 9-16) 63 1)],s.mem,_⟩,_) : Option (State × Event)) = _
  simp only [compareState,trunc]
  rfl

private theorem step106 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+106) (condition : s.reg 16 ||| s.reg 17 ≠ 0) :
    step (env base) u s = some ({s with rip := base+112},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 106 6 {mn := .s (.jcc .a),ops := [.rel (247)]} (by decide) (by decide +kernel)
  change (env base).code (base+106) = some ({mn := .s (.jcc .a),ops := [.rel (247)]},base+112) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (⟨s.reg,s.mem,if W.ofBool (s.reg 16 ||| s.reg 17 = 0) = 0 then base+112 else base+112+(247)⟩,_) : Option (State × Event)) = _
  have z : W.ofBool (s.reg 16 ||| s.reg 17 = 0) = 0 := by simp only [W.ofBool,condition,decide_false]; rfl
  rw [z]
  rfl

private theorem step112 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+112) :
    step (env base) u s = some (compareState s (base+119) 64 (s.reg 6) 1024,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 112 7 {mn := .s .cmp,ops := [.r 6 64,.imm 1024]} (by decide) (by decide +kernel)
  change (env base).code (base+112) = some ({mn := .s .cmp,ops := [.r 6 64,.imm 1024]},base+119) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (⟨setAll s.reg [(16, Op.eval (.borrow 64) (s.reg 6) 1024 0), (19,Op.eval (.ovfSub 64) (s.reg 6) 1024 0), (17,W.ofBool (s.reg 6-1024=0)), (18,W.ext (s.reg 6-1024) 63 1)],s.mem,_⟩,_) : Option (State × Event)) = _
  simp only [compareState,trunc]
  rfl

private theorem step119 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+119) (condition : s.reg 16 ||| s.reg 17 ≠ 0) :
    step (env base) u s = some ({s with rip := base+125},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 119 6 {mn := .s (.jcc .a),ops := [.rel (135)]} (by decide) (by decide +kernel)
  change (env base).code (base+119) = some ({mn := .s (.jcc .a),ops := [.rel (135)]},base+125) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (⟨s.reg,s.mem,if W.ofBool (s.reg 16 ||| s.reg 17 = 0) = 0 then base+125 else base+125+(135)⟩,_) : Option (State × Event)) = _
  have z : W.ofBool (s.reg 16 ||| s.reg 17 = 0) = 0 := by simp only [W.ofBool,condition,decide_false]; rfl
  rw [z]
  rfl

private theorem step125 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+125) :
    step (env base) u s = some (move s (base+129) 8 (s.reg 6+15),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 125 4 {mn := .s .lea,ops := [.r 8 64,.mem {base := some 6,disp := 15}]} (by decide) (by decide +kernel)
  change (env base).code (base+125) = some ({mn := .s .lea,ops := [.r 8 64,.mem {base := some 6,disp := 15}]},base+129) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

private theorem step133 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+133) :
    step (env base) u s = some (move s (base+138) 1 (s.mem.word (s.reg 8*8+(s.reg 7+32)) 8 0),⟨s.rip,s.reg 8*8+(s.reg 7+32),8,false,[]⟩) := by
  have h := decoded_at base 133 5 {mn := .s .mov,ops := [.r 1 64,.mem {base := some 7,index := some (8,8),disp := 32,size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base+133) = some ({mn := .s .mov,ops := [.r 1 64,.mem {base := some 7,index := some (8,8),disp := 32,size := 8}]},base+138) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 8*8+(s.reg 7+32)).toNat % 1 == 0) && true then some (move s (base+138) 1 (s.mem.word (s.reg 8*8+(s.reg 7+32)) 8 0),⟨s.rip,s.reg 8*8+(s.reg 7+32),8,false,[]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem step138 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+138) :
    step (env base) u s = some (testState s (base+141) (s.reg 1),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 138 3 {mn := .s .test,ops := [.r 1 64,.r 1 64]} (by decide) (by decide +kernel)
  change (env base).code (base+138) = some ({mn := .s .test,ops := [.r 1 64,.r 1 64]},base+141) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (⟨setAll s.reg [(16,0),(19,0),(17,W.ofBool (s.reg 1 &&& s.reg 1 = 0)),(18,W.ext (s.reg 1 &&& s.reg 1) 63 1)],s.mem,_⟩,_) : Option (State × Event)) = _
  simp only [BitVec.and_self]
  rfl

private theorem step141 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+141) (condition : s.reg 17 = 0) :
    step (env base) u s = some ({s with rip := base+237},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 141 2 {mn := .s (.jcc .ne),ops := [.rel (94)]} (by decide) (by decide +kernel)
  change (env base).code (base+141) = some ({mn := .s (.jcc .ne),ops := [.rel (94)]},base+143) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (⟨s.reg,s.mem,if W.ofBool (s.reg 17 = 0) = 0 then base+143 else base+143+(94)⟩,_) : Option (State × Event)) = _
  rw [condition]
  simp only [W.ofBool,decide_true]
  have ad : base+143+94 = base+237 := by bv_omega
  change some ({s with rip := base+143+94},_) = _
  rw [ad]
  rfl

private theorem step237 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+237) :
    step (env base) u s = some (move s (base+241) 2 (s.mem.word (s.reg 1+16) 8 0),⟨s.rip,s.reg 1+16,8,false,[s.mem.word (s.reg 1+16) 8 0]⟩) := by
  have h := decoded_at base 237 4 {mn := .s .mov,ops := [.r 2 64,.mem {base := some 1,disp := 16,size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base+237) = some ({mn := .s .mov,ops := [.r 2 64,.mem {base := some 1,disp := 16,size := 8}]},base+241) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 1+16).toNat % 1 == 0) && true then some (move s (base+241) 2 (s.mem.word (s.reg 1+16) 8 0),⟨s.rip,s.reg 1+16,8,false,[s.mem.word (s.reg 1+16) 8 0]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem step241 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+241) :
    step (env base) u s = some (testState s (base+244) (s.reg 2),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 241 3 {mn := .s .test,ops := [.r 2 64,.r 2 64]} (by decide) (by decide +kernel)
  change (env base).code (base+241) = some ({mn := .s .test,ops := [.r 2 64,.r 2 64]},base+244) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (⟨setAll s.reg [(16,0),(19,0),(17,W.ofBool (s.reg 2 &&& s.reg 2 = 0)),(18,W.ext (s.reg 2 &&& s.reg 2) 63 1)],s.mem,_⟩,_) : Option (State × Event)) = _
  simp only [BitVec.and_self]
  rfl

private theorem step244 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+244) (condition : s.reg 17 = 0) :
    step (env base) u s = some ({s with rip := base+246},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 244 2 {mn := .s (.jcc .e),ops := [.rel (-103)]} (by decide) (by decide +kernel)
  change (env base).code (base+244) = some ({mn := .s (.jcc .e),ops := [.rel (-103)]},base+246) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (⟨s.reg,s.mem,if s.reg 17 = 0 then base+246 else base+246+(-103)⟩,_) : Option (State × Event)) = _
  rw [condition]
  rfl

private theorem step246 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+246) :
    step (env base) u s = some (move s (base+249) 0 (s.mem.word (s.reg 2+0) 8 0),⟨s.rip,s.reg 2+0,8,false,[s.mem.word (s.reg 2+0) 8 0]⟩) := by
  have h := decoded_at base 246 3 {mn := .s .mov,ops := [.r 0 64,.mem {base := some 2,size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base+246) = some ({mn := .s .mov,ops := [.r 0 64,.mem {base := some 2,size := 8}]},base+249) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 2+0).toNat % 1 == 0) && true then some (move s (base+249) 0 (s.mem.word (s.reg 2+0) 8 0),⟨s.rip,s.reg 2+0,8,false,[s.mem.word (s.reg 2+0) 8 0]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem step249 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+249) :
    step (env base) u s = some (store s (base+253) (s.reg 1+16) (s.reg 0),⟨s.rip,s.reg 1+16,8,true,[]⟩) := by
  have h := decoded_at base 249 4 {mn := .s .mov,ops := [.mem {base := some 1,disp := 16,size := 8},.r 0 64]} (by decide) (by decide +kernel)
  change (env base).code (base+249) = some ({mn := .s .mov,ops := [.mem {base := some 1,disp := 16,size := 8},.r 0 64]},base+253) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 1+16).toNat % 1 == 0) && true then some (store s (base+253) (s.reg 1+16) (s.reg 0),⟨s.rip,s.reg 1+16,8,true,[]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem step129 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+129) :
    step (env base) u s = some (shiftState s (base+133) (u 19),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 129 4 {mn := .s .shr,ops := [.r 8 64,.imm 4]} (by decide) (by decide +kernel)
  change (env base).code (base+129) = some ({mn := .s .shr,ops := [.r 8 64,.imm 4]},base+133) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

private theorem step253 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+253) :
    step (env base) u s = some (bump s (base+257) (s.reg 1+24),⟨s.rip,s.reg 1+24,8,true,[]⟩) := by
  have h := decoded_at base 253 4 {mn := .s .inc,ops := [.mem {base := some 1,disp := 24,size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base+253) = some ({mn := .s .inc,ops := [.mem {base := some 1,disp := 24,size := 8}]},base+257) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 1+24).toNat % 1 == 0) && true then
    some (bump s (base+257) (s.reg 1+24),⟨s.rip,s.reg 1+24,8,true,[]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem step257 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+257) :
    step (env base) u s = some (zeroState s (base+259),⟨s.rip,0,0,false,[]⟩) := by
  apply ProcessorRun.xor0
  have h := decoded_at base 257 2 {mn := .s .xor,ops := [.r 0 32,.r 0 32]} (by decide) (by decide +kernel)
  change (env base).code (base+257) = some ({mn := .s .xor,ops := [.r 0 32,.r 0 32]},base+259) at h
  rw [pc]
  exact h

private theorem step259 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+259) :
    step (env base) u s = some (retState s,⟨s.rip,s.reg 4,8,false,[]⟩) := by
  apply ProcessorRun.ret
  have h := decoded_at base 259 1 {mn := .s .ret} (by decide) (by decide +kernel)
  change (env base).code (base+259) = some ({mn := .s .ret},base+260) at h
  rw [pc]
  exact h

-- The undefined overflow flag from SHR is overwritten by TEST before use.
def selected (base : W) (s : State) : State :=
  let idx := s.reg 8 >>> 4
  let page := s.mem.word (idx*8+(s.reg 7+32)) 8 0
  testState (move (move s (base+133) 8 idx) (base+138) 1 page) (base+141) page

theorem select_run (base : W) (s : State) (pc : s.rip = base+129) :
    RunWith (fun e => e.isStore = false ∧
      (e.size = 0 ∨ e.size = 8 ∧ e.addr = (s.reg 8 >>> 4)*8+(s.reg 7+32)))
      (env base) s (selected base s) := by
  intro u
  let s1 := shiftState s (base+133) (u 0 19)
  let s2 := move s1 (base+138) 1 (s1.mem.word (s1.reg 8*8+(s1.reg 7+32)) 8 0)
  have exact_out : testState s2 (base+141) (s2.reg 1) = selected base s := by
    simp only [s2,s1,shiftState,selected,move,testState,setAll]
    congr 1
    funext l
    by_cases h8 : l = 8 <;> by_cases h1 : l = 1 <;>
      by_cases h16 : l = 16 <;> by_cases h17 : l = 17 <;>
      by_cases h18 : l = 18 <;> by_cases h19 : l = 19 <;> simp [h8,h1,h16,h17,h18,h19]
  refine ⟨3,[⟨s.rip,0,0,false,[]⟩,
    ⟨base+133,(s.reg 8 >>> 4)*8+(s.reg 7+32),8,false,[]⟩,
    ⟨base+138,0,0,false,[]⟩],?_,?_⟩
  · have a := step129 base s (u 0) pc
    have b := step133 base s1 (u 1) rfl
    have c := step138 base s2 (u 2) rfl
    rw [run,a]
    dsimp only
    rw [run,b]
    dsimp only
    rw [run,c]
    dsimp only [run]
    rw [exact_out]
    rfl
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨rfl,Or.inl rfl⟩
    · exact ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩
    · exact ⟨rfl,Or.inl rfl⟩
def tlsAddress (base : W) (s : State) : W := s.reg 14+(base+268825280)
def localHeap (base : W) (s : State) : W := s.mem.word (tlsAddress base s) 8 0
def bin (s : State) : W := (s.reg 6+15) >>> 4
def binAddress (base : W) (s : State) : W := bin s*8+(localHeap base s+32)
def page (base : W) (s : State) : W := s.mem.word (binAddress base s) 8 0
def block (base : W) (s : State) : W := s.mem.word (page base s+16) 8 0

def Room (base : W) (s : State) : Prop :=
  0 < (s.reg 6).toNat ∧ (s.reg 6).toNat ≤ 1024 ∧ (s.reg 2).toNat ≤ 16 ∧
  localHeap base s ≠ 0 ∧ page base s ≠ 0 ∧ block base s ≠ 0

def Access (base : W) (s : State) (e : Event) : Prop :=
  (e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧
    if e.isStore then e.addr ∈ [page base s+16,page base s+24]
    else e.addr ∈ [tlsAddress base s,binAddress base s,page base s+16,block base s,page base s+24,s.reg 4])

def started (base : W) (s : State) : State :=
  testState (move s (base+3) 9 (s.reg 2)) (base+6) (s.reg 6)
def ranged (base : W) (s : State) : State :=
  compareState {started base s with rip := base+8} (base+15) 64 (s.reg 6) 258048
def aligned (base : W) (s : State) : State :=
  compareState {ranged base s with rip := base+74} (base+81) 64 (s.reg 2) 4096
def gotLocal (base : W) (s : State) : State :=
  let a := move {aligned base s with rip := base+83} (base+86) 0 (s.reg 14)
  let b := move a (base+93) 1 (base+268825280)
  move b (base+97) 7 (localHeap base s)
def tested (base : W) (s : State) : State := testState (gotLocal base s) (base+100) (localHeap base s)
def natural (base : W) (s : State) : State :=
  compareState {tested base s with rip := base+102} (base+106) 64 (s.reg 2) 16
def small (base : W) (s : State) : State :=
  compareState {natural base s with rip := base+112} (base+119) 64 (s.reg 6) 1024
def prepared (base : W) (s : State) : State :=
  move {small base s with rip := base+125} (base+129) 8 (s.reg 6+15)

private theorem cmp_le (s : State) (nx x y : W) (le : x.toNat ≤ y.toNat) :
    (compareState s nx 64 x y).reg 16 ||| (compareState s nx 64 x y).reg 17 ≠ 0 := by
  simp only [compareState,setAll,trunc,Op.eval,W.ofBool]
  by_cases lt : x.toNat < y.toNat
  · simp [Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt,lt]
  · have eq : x = y := BitVec.eq_of_toNat_eq (by omega)
    subst y
    simp

private theorem run_prefix (base : W) (s : State) (pc : s.rip = base) (room : Room base s) :
    RunWith (Access base s) (env base) s (prepared base s) := by
  have nz : s.reg 6 ≠ 0 := by intro z; have h := room.1; rw [z] at h; exact Nat.not_lt_zero _ h
  have large := cmp_le s (base+15) (s.reg 6) 258048 (by change (s.reg 6).toNat ≤ 258048; have := room.2.1; omega)
  have align := cmp_le s (base+81) (s.reg 2) 4096 (by change (s.reg 2).toNat ≤ 4096; have := room.2.2.1; omega)
  have nat := cmp_le s (base+106) (s.reg 2) 16 room.2.2.1
  have sm := cmp_le s (base+119) (s.reg 6) 1024 room.2.1
  have locals := room.2.2.2.1
  simp only [compareState,setAll] at large align nat sm
  apply RunWith.trans (RunWith.one (fun u => step0 base _ u (by simpa using pc)) (Or.inl ⟨rfl,rfl⟩))
  apply RunWith.trans (RunWith.one (fun u => step3 base _ u rfl) (Or.inl ⟨rfl,rfl⟩))
  change RunWith _ _ (started base s) _
  apply RunWith.trans (RunWith.one (fun u => step6 base _ u rfl (by simp [started,testState,setAll,W.ofBool]; exact nz)) (Or.inl ⟨rfl,rfl⟩))
  apply RunWith.trans (RunWith.one (fun u => step8 base _ u rfl) (Or.inl ⟨rfl,rfl⟩))
  change RunWith _ _ (ranged base s) _
  apply RunWith.trans (RunWith.one (fun u => step15 base _ u rfl large) (Or.inl ⟨rfl,rfl⟩))
  apply RunWith.trans (RunWith.one (fun u => step74 base _ u rfl) (Or.inl ⟨rfl,rfl⟩))
  change RunWith _ _ (aligned base s) _
  apply RunWith.trans (RunWith.one (fun u => step81 base _ u rfl align) (Or.inl ⟨rfl,rfl⟩))
  apply RunWith.trans (RunWith.one (fun u => step83 base _ u rfl) (Or.inl ⟨rfl,rfl⟩))
  apply RunWith.trans (RunWith.one (fun u => step86 base _ u rfl) (Or.inl ⟨rfl,rfl⟩))
  apply RunWith.trans (RunWith.one (fun u => step93 base _ u rfl) (Or.inr ⟨rfl,by
    change (base+268825280)+(s.reg 14+0) ∈ _
    have eq : (base+268825280)+(s.reg 14+0) = tlsAddress base s := by simp [tlsAddress,BitVec.add_comm]
    rw [eq]; exact List.Mem.head _⟩))
  have addr : (base+268825280)+(s.reg 14+0) = tlsAddress base s := by simp [tlsAddress,BitVec.add_comm]
  change RunWith _ _ (move _ (base+97) 7 (s.mem.word ((base+268825280)+(s.reg 14+0)) 8 0)) _
  rw [addr]
  change RunWith _ _ (gotLocal base s) _
  apply RunWith.trans (RunWith.one (fun u => step97 base _ u rfl) (Or.inl ⟨rfl,rfl⟩))
  change RunWith _ _ (tested base s) _
  apply RunWith.trans (RunWith.one (fun u => step100 base _ u rfl (by simp [tested,testState,setAll,W.ofBool]; exact locals)) (Or.inl ⟨rfl,rfl⟩))
  apply RunWith.trans (RunWith.one (fun u => step102 base _ u rfl) (Or.inl ⟨rfl,rfl⟩))
  change RunWith _ _ (natural base s) _
  apply RunWith.trans (RunWith.one (fun u => step106 base _ u rfl nat) (Or.inl ⟨rfl,rfl⟩))
  apply RunWith.trans (RunWith.one (fun u => step112 base _ u rfl) (Or.inl ⟨rfl,rfl⟩))
  change RunWith _ _ (small base s) _
  apply RunWith.trans (RunWith.one (fun u => step119 base _ u rfl sm) (Or.inl ⟨rfl,rfl⟩))
  exact RunWith.one (fun u => step125 base _ u rfl) (Or.inl ⟨rfl,rfl⟩)

def chosen (base : W) (s : State) : State := selected base (prepared base s)
def gotBlock (base : W) (s : State) : State :=
  testState (move {chosen base s with rip := base+237} (base+241) 2 (block base s)) (base+244) (block base s)
def nextBlock (base : W) (s : State) : W := s.mem.word (block base s) 8 0
def removed (base : W) (s : State) : State :=
  let a := move {gotBlock base s with rip := base+246} (base+249) 0 (nextBlock base s)
  store a (base+253) (page base s+16) (nextBlock base s)
def counted (base : W) (s : State) : State := bump (removed base s) (base+257) (page base s+24)
def raw (base : W) (s : State) : State := retState (zeroState (counted base s) (base+259))

private theorem run_selected (base : W) (s : State) :
    RunWith (Access base s) (env base) (prepared base s) (chosen base s) := by
  intro u
  obtain ⟨n,es,ran,safe⟩ := select_run base (prepared base s) rfl u
  refine ⟨n,es,ran,?_⟩
  intro e he
  rcases safe e he with ⟨nostore,zero | ⟨size,addr⟩⟩
  · exact Or.inl ⟨zero,nostore⟩
  · refine Or.inr ⟨size,?_⟩
    rw [nostore]
    change e.addr ∈ [tlsAddress base s,binAddress base s,page base s+16,block base s,page base s+24,s.reg 4]
    change e.addr = binAddress base s at addr
    rw [addr]
    exact List.Mem.tail _ (List.Mem.head _)

attribute [local irreducible] Mem.word Mem.write

private theorem run_finish (base : W) (s : State) (room : Room base s) :
    RunWith (Access base s) (env base) (chosen base s) (raw base s) := by
  have p := room.2.2.2.2.1
  have b := room.2.2.2.2.2
  apply RunWith.trans (RunWith.one (fun u => step141 base _ u rfl (by
    change W.ofBool (page base s = 0) = 0
    simp only [W.ofBool,p,decide_false]; rfl)) (Or.inl ⟨rfl,rfl⟩))
  apply RunWith.trans (RunWith.one (fun u => step237 base _ u rfl) (Or.inr ⟨rfl,by
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩))
  apply RunWith.trans (RunWith.one (fun u => step241 base _ u rfl) (Or.inl ⟨rfl,rfl⟩))
  change RunWith _ _ (gotBlock base s) _
  apply RunWith.trans (RunWith.one (fun u => step244 base _ u rfl (by
    change W.ofBool (block base s = 0) = 0
    simp only [W.ofBool,b,decide_false]; rfl)) (Or.inl ⟨rfl,rfl⟩))
  apply RunWith.trans (RunWith.one (fun u => step246 base _ u rfl) (Or.inr ⟨rfl,by
    change block base s+0 ∈ _
    rw [show block base s+0 = block base s by bv_omega]
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩))
  change RunWith _ _ (move _ (base+249) 0 (s.mem.word (block base s+0) 8 0)) _
  rw [show block base s+0 = block base s by bv_omega]
  apply RunWith.trans (RunWith.one (fun u => step249 base _ u rfl) (Or.inr ⟨rfl,List.Mem.head _⟩))
  change RunWith _ _ (removed base s) _
  apply RunWith.trans (RunWith.one (fun u => step253 base _ u rfl) (Or.inr ⟨rfl,List.Mem.tail _ (List.Mem.head _)⟩))
  change RunWith _ _ (counted base s) _
  apply RunWith.trans (RunWith.one (fun u => step257 base _ u rfl) (Or.inl ⟨rfl,rfl⟩))
  exact RunWith.one (fun u => step259 base _ u rfl) (Or.inr ⟨rfl,by
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩)

private theorem runs (base : W) (s : State) (pc : s.rip = base) (room : Room base s) :
    RunWith (Access base s) (env base) s (raw base s) :=
  (run_prefix base s pc room).trans ((run_selected base s).trans (run_finish base s room))

def used (base : W) (s : State) : W := s.mem.word (page base s+24) 8 0
def memory (base : W) (s : State) : Mem :=
  (s.mem.write (page base s+16) 8 [nextBlock base s]).write (page base s+24) 8 [used base s+1]
def ReturnSeparate (base : W) (s : State) : Prop :=
  ∀ a ∈ [page base s+16,page base s+24], ∀ j < 8, 8 ≤ (s.reg 4+BitVec.ofNat 64 j-a).toNat

def output (base : W) (s : State) : State :=
  {reg := setAll s.reg [(0,0),(1,page base s),(2,block base s),(4,s.reg 4+8),
      (7,localHeap base s),(8,bin s),(9,s.reg 2),(16,0),(17,1),(18,0),(19,0)]
   mem := memory base s
   rip := s.mem.word (s.reg 4) 8 0}

private theorem used_kept (m : Mem) (p v : W) :
    (m.write (p+16) 8 [v]).word (p+24) 8 0 = m.word (p+24) 8 0 := by
  apply ProcessorRun.word_outside
  intro j hj
  have sub : p+24+BitVec.ofNat 64 j-(p+16) = BitVec.ofNat 64 (j+8) := by
    simp only [BitVec.ofNat_add]
    bv_omega
  rw [sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j+8 < 2^64)]
  omega

private theorem raw_mem (base : W) (s : State) : (raw base s).mem = memory base s := by
  change (s.mem.write (page base s+16) 8 [nextBlock base s]).write (page base s+24)
    8 [(s.mem.write (page base s+16) 8 [nextBlock base s]).word (page base s+24) 8 0+1] = _
  rw [used_kept]
  rfl

private theorem raw_ret (base : W) (s : State) (sep : ReturnSeparate base s) :
    (raw base s).rip = s.mem.word (s.reg 4) 8 0 := by
  change (raw base s).mem.word (s.reg 4) 8 0 = _
  rw [raw_mem]
  unfold memory
  rw [ProcessorRun.word_outside _ _ _ _ (sep _ (by simp)),
      ProcessorRun.word_outside _ _ _ _ (sep _ (by simp))]

private theorem ret_other (s : State) (l : Loc) (h : l ≠ 4) : (retState s).reg l = s.reg l := by
  simp only [retState,h,ite_false]
private theorem zero_other (s : State) (nx : W) (l : Loc)
    (h0 : l ≠ 0) (h16 : l ≠ 16) (h17 : l ≠ 17) (h18 : l ≠ 18) (h19 : l ≠ 19) :
    (zeroState s nx).reg l = s.reg l := by
  simp only [zeroState,h0,h16,h17,h18,h19,false_or,ite_false]
private theorem bump_other (s : State) (nx a : W) (l : Loc)
    (h17 : l ≠ 17) (h18 : l ≠ 18) (h19 : l ≠ 19) : (bump s nx a).reg l = s.reg l := by
  simp only [bump,setAll,h17,h18,h19,ite_false]
private theorem test_other (s : State) (nx a : W) (l : Loc)
    (h16 : l ≠ 16) (h17 : l ≠ 17) (h18 : l ≠ 18) (h19 : l ≠ 19) : (testState s nx a).reg l = s.reg l := by
  simp only [testState,setAll,h16,h17,h18,h19,ite_false]
private theorem move_other (s : State) (nx v : W) (d l : Loc) (h : l ≠ d) :
    (move s nx d v).reg l = s.reg l := by simp only [move,h,ite_false]
private theorem tail_reg (base : W) (s : State) (l : Loc)
    (h0 : l ≠ 0) (h4 : l ≠ 4) (h16 : l ≠ 16) (h17 : l ≠ 17) (h18 : l ≠ 18) (h19 : l ≠ 19) :
    (raw base s).reg l = (gotBlock base s).reg l := by
  rw [raw,ret_other _ _ h4,zero_other _ _ _ h0 h16 h17 h18 h19]
  rw [counted,bump_other _ _ _ _ h17 h18 h19]
  change (move {gotBlock base s with rip := base+246} (base+249) 0 (nextBlock base s)).reg l = _
  exact move_other _ _ _ _ _ h0

private theorem raw_known_0 (base : W) (s : State) : (raw base s).reg 0 = (output base s).reg 0 := by rfl

private theorem prep_mem (base : W) (s : State) : (prepared base s).mem = s.mem := rfl
private theorem prep_idx (base : W) (s : State) : (prepared base s).reg 8 = s.reg 6+15 := rfl
private theorem prep_ptr (base : W) (s : State) : (prepared base s).reg 7 = localHeap base s := rfl
attribute [local irreducible] chosen
private theorem raw_page (base : W) (s : State) : (raw base s).reg 1 = (chosen base s).reg 1 := by
  rw [tail_reg base s 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  rw [gotBlock,test_other _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
  exact move_other _ _ _ _ _ (by decide)

private theorem chosen_page (base : W) (s : State) :
    (chosen base s).reg 1 = (prepared base s).mem.word
      (((prepared base s).reg 8 >>> 4)*8+((prepared base s).reg 7+32)) 8 0 := by unfold chosen selected; rfl
private theorem raw_known_1 (base : W) (s : State) : (raw base s).reg 1 = (output base s).reg 1 := by
  rw [raw_page,chosen_page,prep_mem,prep_idx,prep_ptr]
  rfl

private theorem raw_known_2 (base : W) (s : State) : (raw base s).reg 2 = (output base s).reg 2 := by
  rw [tail_reg base s 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  rw [gotBlock,test_other _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
  rfl


private theorem raw_known_4 (base : W) (s : State) : (raw base s).reg 4 = (output base s).reg 4 := by
  change (zeroState (counted base s) (base+259)).reg 4+8 = _
  rw [zero_other _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  rw [counted,bump_other _ _ _ _ (by decide) (by decide) (by decide)]
  change (move {gotBlock base s with rip := base+246} (base+249) 0 (nextBlock base s)).reg 4+8 = _
  rw [move_other _ _ _ _ _ (by decide)]
  unfold gotBlock chosen selected
  rfl


private theorem raw_known_7 (base : W) (s : State) : (raw base s).reg 7 = (output base s).reg 7 := by
  rw [tail_reg base s 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  rw [gotBlock,test_other _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
  rw [move_other _ _ _ _ _ (by decide)]
  unfold chosen selected
  rfl


private theorem raw_known_8 (base : W) (s : State) : (raw base s).reg 8 = (output base s).reg 8 := by
  rw [tail_reg base s 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  rw [gotBlock,test_other _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
  rw [move_other _ _ _ _ _ (by decide)]
  unfold chosen selected
  rfl


private theorem raw_known_9 (base : W) (s : State) : (raw base s).reg 9 = (output base s).reg 9 := by
  rw [tail_reg base s 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  rw [gotBlock,test_other _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
  rw [move_other _ _ _ _ _ (by decide)]
  unfold chosen selected
  rfl


private theorem raw_known_16 (base : W) (s : State) : (raw base s).reg 16 = (output base s).reg 16 := by rfl

private theorem raw_known_17 (base : W) (s : State) : (raw base s).reg 17 = (output base s).reg 17 := by rfl

private theorem raw_known_18 (base : W) (s : State) : (raw base s).reg 18 = (output base s).reg 18 := by rfl

private theorem raw_known_19 (base : W) (s : State) : (raw base s).reg 19 = (output base s).reg 19 := by rfl

private theorem raw_known (base : W) (s : State) (l : Loc)
    (h : l ∈ [0,1,2,4,7,8,9,16,17,18,19]) : (raw base s).reg l = (output base s).reg l := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw_known_0 base s
  · exact raw_known_1 base s
  · exact raw_known_2 base s
  · exact raw_known_4 base s
  · exact raw_known_7 base s
  · exact raw_known_8 base s
  · exact raw_known_9 base s
  · exact raw_known_16 base s
  · exact raw_known_17 base s
  · exact raw_known_18 base s
  · exact raw_known_19 base s

private theorem raw_frame (base : W) (s : State) (l : Loc)
    (h : l ∉ [0,1,2,4,7,8,9,16,17,18,19]) : (raw base s).reg l = (output base s).reg l := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  rcases h with ⟨h0,h1,h2,h4,h7,h8,h9,h16,h17,h18,h19⟩
  rw [tail_reg base s l h0 h4 h16 h17 h18 h19]
  simp only [gotBlock,testState,setAll,h16,h17,h18,h19,ite_false,move,h2]
  simp only [chosen,selected,testState,setAll,h16,h17,h18,h19,ite_false,move,h1,h8]
  simp only [prepared,move,h8,ite_false]
  simp only [small,compareState,setAll,h16,h17,h18,h19,ite_false]
  simp only [natural,compareState,setAll,h16,h17,h18,h19,ite_false]
  simp only [tested,testState,setAll,h16,h17,h18,h19,ite_false]
  simp only [gotLocal,move,h0,h1,h7,ite_false]
  simp only [aligned,compareState,setAll,h16,h17,h18,h19,ite_false]
  simp only [ranged,compareState,setAll,h16,h17,h18,h19,ite_false]
  simp only [started,testState,setAll,h16,h17,h18,h19,ite_false,move,h9]
  simp only [output,setAll,h0,h1,h2,h4,h7,h8,h9,h16,h17,h18,h19,ite_false]

private theorem raw_exact (base : W) (s : State) (sep : ReturnSeparate base s) :
    raw base s = output base s := by
  have mm := raw_mem base s
  have rr := raw_ret base s sep
  have regs : (raw base s).reg = (output base s).reg := by
    funext l
    by_cases h : l ∈ [0,1,2,4,7,8,9,16,17,18,19]
    · exact raw_known base s l h
    · exact raw_frame base s l h
  cases eq : raw base s with
  | mk r m ip =>
    rw [eq] at mm rr regs
    cases regs
    cases mm
    cases rr
    rfl

def CodeSeparate (base : W) (s : State) : Prop :=
  ∀ a ∈ [page base s+16,page base s+24], ∀ k < bs.length, 8 ≤ (base+BitVec.ofNat 64 k-a).toNat

private theorem misses (base : W) (s : State) (sep : CodeSeparate base s) (e : Event)
    (access : Access base s e) : Isa.Link.Misses (ProcessorRun.image bs) base e := by
  intro stored k hk
  rcases access with ⟨_,no⟩ | ⟨size,addr⟩
  · simp [stored] at no
  · rw [stored] at addr
    rw [size]
    exact Nat.not_lt.mpr (sep e.addr addr k hk)

-- A nonempty small-bin free list supplies a block without executing a callee.
-- Ownership and establishment of the heap layout remain separate obligations.
theorem result (base : W) (s : State) (u : Nat → Loc → W)
    (loaded : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base)
    (room : Room base s) (ret : ReturnSeparate base s) (code : CodeSeparate base s) :
    ∃ n es, runM X86.fetch Observer.standard n u s = some (output base s,es) ∧
      ∀ e ∈ es, Access base s e ∧ (ProcessorRun.image bs).Runs base e := by
  obtain ⟨n,es,ran,safe⟩ := runs base s pc room u
  have inside := ProcessorRun.run_inside bs base Observer.standard n u s _ es ran
  have fetched := ProcessorRun.run_loaded bs base Observer.standard n u s _ es loaded ran
    (fun e he => misses base s code e (safe e he))
  rw [raw_exact base s ret] at fetched
  exact ⟨n,es,fetched,fun e he => ⟨safe e he,inside e he⟩⟩

#print axioms result

-- The small-size class is the mathematical ceiling of size/16.
theorem bin_spec (s : State) (positive : 0 < (s.reg 6).toNat) (small : (s.reg 6).toNat ≤ 1024) :
    (bin s).toNat = ((s.reg 6).toNat+15)/16 ∧ 1 ≤ (bin s).toNat ∧ (bin s).toNat ≤ 64 := by
  have amount : (s.reg 6+15).toNat = (s.reg 6).toNat+15 := by
    rw [BitVec.toNat_add]
    change ((s.reg 6).toNat+15)%2^64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have exact_bin : (bin s).toNat = ((s.reg 6).toNat+15)/16 := by
    unfold bin
    rw [BitVec.toNat_ushiftRight,amount,Nat.shiftRight_eq_div_pow]
  rw [exact_bin]
  omega

private theorem head_kept (m : Mem) (p v : W) :
    (m.write (p+24) 8 [v]).word (p+16) 8 0 = m.word (p+16) 8 0 := by
  apply ProcessorRun.word_outside
  intro j hj
  have sub : p+16+BitVec.ofNat 64 j-(p+24) = BitVec.ofNat 64 j-8 := by bv_omega
  rw [sub,BitVec.toNat_sub,BitVec.toNat_ofNat]
  change 8 ≤ (2^64-8+j%2^64)%2^64
  omega

-- The two metadata writes remove the selected head and increment usage without wrap.
theorem metadata (base : W) (s : State) (count : (used base s).toNat < 2^64-1) :
    (output base s).reg 0 = 0 ∧ (output base s).reg 2 = block base s ∧
    (output base s).mem.word (page base s+16) 8 0 = nextBlock base s ∧
    ((output base s).mem.word (page base s+24) 8 0).toNat = (used base s).toNat+1 := by
  refine ⟨rfl,rfl,?_,?_⟩
  · change (memory base s).word (page base s+16) 8 0 = _
    unfold memory
    rw [head_kept,ProcessorRun.word_write]
  · change ((memory base s).word (page base s+24) 8 0).toNat = _
    unfold memory
    rw [ProcessorRun.word_write,BitVec.toNat_add]
    change ((used base s).toNat+1)%2^64 = _
    exact Nat.mod_eq_of_lt (by omega)

#print axioms bin_spec
#print axioms metadata

-- The five words determining the small-bin metadata reads.
def metadataReads (base : W) (s : State) : List W :=
  [tlsAddress base s,binAddress base s,page base s+16,block base s,page base s+24]

theorem metadata_congr (base : W) (s t : State)
    (tls : s.reg 14 = t.reg 14) (size : s.reg 6 = t.reg 6)
    (same : ∀ a ∈ metadataReads base t, s.mem.word a 8 0 = t.mem.word a 8 0) :
    localHeap base s = localHeap base t ∧ page base s = page base t ∧
    block base s = block base t ∧ nextBlock base s = nextBlock base t ∧
    used base s = used base t := by
  have localEq : localHeap base s = localHeap base t := by
    unfold localHeap tlsAddress
    rw [tls]
    exact same _ (by simp [metadataReads,tlsAddress])
  have binEq : binAddress base s = binAddress base t := by
    simp only [binAddress,bin,size,localEq]
  have pageEq : page base s = page base t := by
    unfold page
    rw [binEq]
    exact same _ (by simp [metadataReads])
  have blockEq : block base s = block base t := by
    unfold block
    rw [pageEq]
    exact same _ (by simp [metadataReads])
  refine ⟨localEq,pageEq,blockEq,?_,?_⟩
  · unfold nextBlock
    rw [blockEq]
    exact same _ (by simp [metadataReads])
  · unfold used
    rw [pageEq]
    exact same _ (by simp [metadataReads])

#print axioms metadata_congr

end ProcessorHeap
