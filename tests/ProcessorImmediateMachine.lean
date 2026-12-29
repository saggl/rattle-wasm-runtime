-- SPDX-License-Identifier: Apache-2.0
import ProcessorLeb128
open Isa Isa.Core Isa.X86
open ProcessorRun (move compareState RunWith)
open ProcessorDecoder
namespace ProcessorImmediate
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option Elab.async false
attribute [local irreducible] Mem.word Mem.write
-- INPUTS
def env (base : W) : Env := (ProcessorRun.codeEnv bs base).seenBy Observer.standard
private theorem decoded_at (base : W) (offset len : Nat) (i : Instr)
    (small : offset < 2^64) (dec : decode (bs.drop offset) = some (i,len)) :
    (env base).code (base + BitVec.ofNat 64 offset) =
      some (i.seenBy Observer.standard, base + BitVec.ofNat 64 (offset+len)) :=
  ProcessorRun.code_at bs base Observer.standard offset len i small dec

def pointer (s : State) := s.mem.word (s.reg 4+72) 8 0
def length (s : State) := s.mem.word (s.reg 4+80) 8 0
def opcode (s : State) := (s.mem (s.reg 4+168)).setWidth 64

def target (base : W) := base-49980

theorem step0 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+0) :
    step (env base) u s = some (move s (base+5) 7 (pointer s),⟨s.rip,s.reg 4+72,8,false,[pointer s]⟩) := by
  have h := decoded_at base 0 5 {mn := .s .mov, ops := [.r 7 64, .mem {base := some 4, disp := 72, size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base+0) = some ({mn := .s .mov, ops := [.r 7 64, .mem {base := some 4, disp := 72, size := 8}]},base+5) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4+72).toNat % 1 == 0) && true then
    some (move s (base+5) 7 (pointer s),⟨s.rip,s.reg 4+72,8,false,[pointer s]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

theorem step5 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+5) :
    step (env base) u s = some (move s (base+10) 6 (length s),⟨s.rip,s.reg 4+80,8,false,[length s]⟩) := by
  have h := decoded_at base 5 5 {mn := .s .mov, ops := [.r 6 64, .mem {base := some 4, disp := 80, size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base+5) = some ({mn := .s .mov, ops := [.r 6 64, .mem {base := some 4, disp := 80, size := 8}]},base+10) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4+80).toNat % 1 == 0) && true then
    some (move s (base+10) 6 (length s),⟨s.rip,s.reg 4+80,8,false,[length s]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

theorem step10 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+10) :
    step (env base) u s = some (move s (base+20) 2 (2^32),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 10 10 {mn := .s .mov, ops := [.r 2 64, .imm (2^32)]} (by decide) (by decide +kernel)
  change (env base).code (base+10) = some ({mn := .s .mov, ops := [.r 2 64, .imm (2^32)]},base+20) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step20 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+20) :
    step (env base) u s = some (pushState s (target base) (base+25),⟨s.rip,s.reg 4-8,8,true,[]⟩) := by
  have h := decoded_at base 20 5 {mn := .s .call, ops := [.rel (-50005)]} (by decide) (by decide +kernel)
  change (env base).code (base+20) = some ({mn := .s .call, ops := [.rel (-50005)]},base+25) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4-8).toNat % 1 == 0) && true then
    some (⟨setAll s.reg [(4,s.reg 4-8)],s.mem.write (s.reg 4-8) 8 [base+25],base+25+(-50005)⟩,
      ⟨s.rip,s.reg 4-8,8,true,[]⟩) else none : Option (State × Event)) = _
  have pc' : base+25+(-50005) = target base := by unfold target; bv_omega
  simp only [Nat.mod_one,Nat.reduceBEq,Bool.and_self,↓reduceIte,pc',pushState]

theorem step25 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+25) :
    step (env base) u s = some (move s (base+28) 10 (s.reg 0),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 25 3 {mn := .s .mov, ops := [.r 10 64, .r 0 64]} (by decide) (by decide +kernel)
  change (env base).code (base+25) = some ({mn := .s .mov, ops := [.r 10 64, .r 0 64]},base+28) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step28 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+28) :
    step (env base) u s = some (move s (base+31) 9 (s.reg 2),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 28 3 {mn := .s .mov, ops := [.r 9 64, .r 2 64]} (by decide) (by decide +kernel)
  change (env base).code (base+28) = some ({mn := .s .mov, ops := [.r 9 64, .r 2 64]},base+31) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step31 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+31) :
    step (env base) u s = some (compareState s (base+35) 32 (W.ext (s.reg 10) 0 32) 1,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 31 4 {mn := .s .cmp, ops := [.r 10 32, .imm 1]} (by decide) (by decide +kernel)
  change (env base).code (base+31) = some ({mn := .s .cmp, ops := [.r 10 32, .imm 1]},base+35) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

theorem step35 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+35) :
    step (env base) u s = some ({s with rip := if s.reg 17 = 0 then base+2287 else base+41},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 35 6 {mn := .s (.jcc .ne), ops := [.rel 2246]} (by decide) (by decide +kernel)
  change (env base).code (base+35) = some ({mn := .s (.jcc .ne), ops := [.rel 2246]},base+41) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (⟨s.reg,s.mem,if W.ofBool (s.reg 17 = 0) = 0 then base+41 else base+41+2246⟩,
    ⟨s.rip,0,0,false,[]⟩) : Option (State × Event)) = _
  by_cases z : s.reg 17 = 0 <;> simp [W.ofBool,z,BitVec.add_assoc]

theorem step41 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+41) :
    step (env base) u s = some (move s (base+44) 5 (W.ext (s.reg 9) 0 32),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 41 3 {mn := .s .mov, ops := [.r 5 32, .r 9 32]} (by decide) (by decide +kernel)
  change (env base).code (base+41) = some ({mn := .s .mov, ops := [.r 5 32, .r 9 32]},base+44) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (move s (base+44) 5 (W.ext (W.ext (s.reg 9) 0 32) 0 32),⟨s.rip,0,0,false,[]⟩) : Option (State × Event)) = _
  simp [W.ext]

theorem step44 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+44) :
    step (env base) u s = some (compareState s (base+53) 8 (opcode s) 17,⟨s.rip,s.reg 4+168,1,false,[]⟩) := by
  have h := decoded_at base 44 9 {mn := .s .cmp, ops := [.mem {base := some 4, disp := 168, size := 1}, .imm 17]} (by decide) (by decide +kernel)
  change (env base).code (base+44) = some ({mn := .s .cmp, ops := [.mem {base := some 4, disp := 168, size := 1}, .imm 17]},base+53) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4+168).toNat % 1 == 0) && true then
    some (compareState s (base+53) 8 (s.mem.word (s.reg 4+168) 1 0) 17,
      ⟨s.rip,s.reg 4+168,1,false,[]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one,opcode,Mem.word,Mem.readNat]

theorem step53 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+53) :
    step (env base) u s = some ({s with rip := if s.reg 17 = 0 then base+218 else base+59},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 53 6 {mn := .s (.jcc .ne), ops := [.rel 159]} (by decide) (by decide +kernel)
  change (env base).code (base+53) = some ({mn := .s (.jcc .ne), ops := [.rel 159]},base+59) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (⟨s.reg,s.mem,if W.ofBool (s.reg 17 = 0) = 0 then base+59 else base+59+159⟩,
    ⟨s.rip,0,0,false,[]⟩) : Option (State × Event)) = _
  by_cases z : s.reg 17 = 0 <;> simp [W.ofBool,z,BitVec.add_assoc]

end ProcessorImmediate
