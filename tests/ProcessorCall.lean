-- SPDX-License-Identifier: Apache-2.0
-- Native call setup and result continuation; the callee is not assumed or executed.
import ProcessorRun
open Isa Isa.Core Isa.X86
open ProcessorRun (move compareState RunWith)
namespace ProcessorCall
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option Elab.async false
-- INPUTS

def env (base : W) : Env := (ProcessorRun.codeEnv bs base).seenBy Observer.standard
private theorem decoded_at (base : W) (offset len : Nat) (i : Instr)
    (small : offset < 2^64) (dec : decode (bs.drop offset) = some (i,len)) :
    (env base).code (base + BitVec.ofNat 64 offset) =
      some (i.seenBy Observer.standard, base + BitVec.ofNat 64 (offset+len)) :=
  ProcessorRun.code_at bs base Observer.standard offset len i small dec

def loadWord (m : Mem) (sp : W) (off : Nat) : W := m.word (sp + BitVec.ofNat 64 off) 8 0
def storeWord (m : Mem) (sp : W) (off : Nat) (v : W) : Mem := m.write (sp + BitVec.ofNat 64 off) 8 [v]

theorem load_store (m : Mem) (sp v : W) (a b : Nat)
    (ha : a+8 ≤ 2^64) (hb : b+8 ≤ 2^64) (sep : a+8 ≤ b ∨ b+8 ≤ a) :
    loadWord (storeWord m sp b v) sp a = loadWord m sp a := by
  apply Isa.Abi.word_congr
  intro j hj _
  simp only [storeWord,Mem.write,Nat.mul_zero,Nat.zero_add]
  have diff : sp + BitVec.ofNat 64 a + BitVec.ofNat 64 j - (sp + BitVec.ofNat 64 b) =
      BitVec.ofNat 64 (a+j) - BitVec.ofNat 64 b := by
    simp only [BitVec.ofNat_add]
    bv_omega
  rw [diff]
  have outside : ¬ (BitVec.ofNat 64 (a+j) - BitVec.ofNat 64 b).toNat < 8 := by
    simp only [BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  rw [ite_eq_right outside]

def storeState (s : State) (nx : W) (off : Nat) (v : W) : State :=
  {s with mem := storeWord s.mem (s.reg 4) off v, rip := nx}

def called (s : State) (target ret : W) : State :=
  {s with
    reg := (fun l => if l = 4 then s.reg 4-8 else s.reg l)
    mem := s.mem.write (s.reg 4-8) 8 [ret]
    rip := target}

private theorem step0 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+0) :
    step (env base) u s = some (move s (base+5) 11 (loadWord s.mem (s.reg 4) 56), ⟨s.rip, s.reg 4+56, 8, false, [loadWord s.mem (s.reg 4) 56]⟩) := by
  have h := decoded_at base 0 5 {mn := .s .mov, ops := [.r 11 64, .mem {base := some 4, disp := 56, size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base+0) = some ({mn := .s .mov, ops := [.r 11 64, .mem {base := some 4, disp := 56, size := 8}]}, base+5) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4+56).toNat % 1 == 0) && true then
    some (move s (base+5) 11 (loadWord s.mem (s.reg 4) 56), ⟨s.rip, s.reg 4+56, 8, false, [loadWord s.mem (s.reg 4) 56]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem step5 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+5) :
    step (env base) u s = some (storeState s (base+13) 296 (s.reg 11), ⟨s.rip, s.reg 4+296, 8, true, []⟩) := by
  have h := decoded_at base 5 8 {mn := .s .mov, ops := [.mem {base := some 4, disp := 296, size := 8}, .r 11 64]} (by decide) (by decide +kernel)
  change (env base).code (base+5) = some ({mn := .s .mov, ops := [.mem {base := some 4, disp := 296, size := 8}, .r 11 64]}, base+13) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4+296).toNat % 1 == 0) && true then
    some (storeState s (base+13) 296 (s.reg 11), ⟨s.rip, s.reg 4+296, 8, true, []⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem step13 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+13) :
    step (env base) u s = some (move s (base+18) 11 (loadWord s.mem (s.reg 4) 64), ⟨s.rip, s.reg 4+64, 8, false, [loadWord s.mem (s.reg 4) 64]⟩) := by
  have h := decoded_at base 13 5 {mn := .s .mov, ops := [.r 11 64, .mem {base := some 4, disp := 64, size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base+13) = some ({mn := .s .mov, ops := [.r 11 64, .mem {base := some 4, disp := 64, size := 8}]}, base+18) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4+64).toNat % 1 == 0) && true then
    some (move s (base+18) 11 (loadWord s.mem (s.reg 4) 64), ⟨s.rip, s.reg 4+64, 8, false, [loadWord s.mem (s.reg 4) 64]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem step18 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+18) :
    step (env base) u s = some (storeState s (base+26) 304 (s.reg 11), ⟨s.rip, s.reg 4+304, 8, true, []⟩) := by
  have h := decoded_at base 18 8 {mn := .s .mov, ops := [.mem {base := some 4, disp := 304, size := 8}, .r 11 64]} (by decide) (by decide +kernel)
  change (env base).code (base+18) = some ({mn := .s .mov, ops := [.mem {base := some 4, disp := 304, size := 8}, .r 11 64]}, base+26) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4+304).toNat % 1 == 0) && true then
    some (storeState s (base+26) 304 (s.reg 11), ⟨s.rip, s.reg 4+304, 8, true, []⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem step26 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+26) :
    step (env base) u s = some (move s (base+31) 11 (loadWord s.mem (s.reg 4) 72), ⟨s.rip, s.reg 4+72, 8, false, [loadWord s.mem (s.reg 4) 72]⟩) := by
  have h := decoded_at base 26 5 {mn := .s .mov, ops := [.r 11 64, .mem {base := some 4, disp := 72, size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base+26) = some ({mn := .s .mov, ops := [.r 11 64, .mem {base := some 4, disp := 72, size := 8}]}, base+31) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4+72).toNat % 1 == 0) && true then
    some (move s (base+31) 11 (loadWord s.mem (s.reg 4) 72), ⟨s.rip, s.reg 4+72, 8, false, [loadWord s.mem (s.reg 4) 72]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem step31 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+31) :
    step (env base) u s = some (storeState s (base+39) 312 (s.reg 11), ⟨s.rip, s.reg 4+312, 8, true, []⟩) := by
  have h := decoded_at base 31 8 {mn := .s .mov, ops := [.mem {base := some 4, disp := 312, size := 8}, .r 11 64]} (by decide) (by decide +kernel)
  change (env base).code (base+31) = some ({mn := .s .mov, ops := [.mem {base := some 4, disp := 312, size := 8}, .r 11 64]}, base+39) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4+312).toNat % 1 == 0) && true then
    some (storeState s (base+39) 312 (s.reg 11), ⟨s.rip, s.reg 4+312, 8, true, []⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem step39 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+39) :
    step (env base) u s = some (storeState s (base+43) 0 (s.reg 3), ⟨s.rip, s.reg 4+0, 8, true, []⟩) := by
  have h := decoded_at base 39 4 {mn := .s .mov, ops := [.mem {base := some 4, disp := 0, size := 8}, .r 3 64]} (by decide) (by decide +kernel)
  change (env base).code (base+39) = some ({mn := .s .mov, ops := [.mem {base := some 4, disp := 0, size := 8}, .r 3 64]}, base+43) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4+0).toNat % 1 == 0) && true then
    some (storeState s (base+43) 0 (s.reg 3), ⟨s.rip, s.reg 4+0, 8, true, []⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem step43 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+43) :
    step (env base) u s = some (move s (base+51) 0 (s.reg 4+296), ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 43 8 {mn := .s .lea, ops := [.r 0 64, .mem {base := some 4, disp := 296}]} (by decide) (by decide +kernel)
  change (env base).code (base+43) = some ({mn := .s .lea, ops := [.r 0 64, .mem {base := some 4, disp := 296}]}, base+51) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

private theorem step51 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+51) :
    step (env base) u s = some (storeState s (base+56) 8 (s.reg 0), ⟨s.rip, s.reg 4+8, 8, true, []⟩) := by
  have h := decoded_at base 51 5 {mn := .s .mov, ops := [.mem {base := some 4, disp := 8, size := 8}, .r 0 64]} (by decide) (by decide +kernel)
  change (env base).code (base+51) = some ({mn := .s .mov, ops := [.mem {base := some 4, disp := 8, size := 8}, .r 0 64]}, base+56) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4+8).toNat % 1 == 0) && true then
    some (storeState s (base+56) 8 (s.reg 0), ⟨s.rip, s.reg 4+8, 8, true, []⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem step56 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+56) :
    step (env base) u s = some (move s (base+61) 6 (loadWord s.mem (s.reg 4) 24), ⟨s.rip, s.reg 4+24, 8, false, [loadWord s.mem (s.reg 4) 24]⟩) := by
  have h := decoded_at base 56 5 {mn := .s .mov, ops := [.r 6 64, .mem {base := some 4, disp := 24, size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base+56) = some ({mn := .s .mov, ops := [.r 6 64, .mem {base := some 4, disp := 24, size := 8}]}, base+61) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4+24).toNat % 1 == 0) && true then
    some (move s (base+61) 6 (loadWord s.mem (s.reg 4) 24), ⟨s.rip, s.reg 4+24, 8, false, [loadWord s.mem (s.reg 4) 24]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem step61 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+61) :
    step (env base) u s = some (move s (base+64) 2 (s.reg 7), ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 61 3 {mn := .s .mov, ops := [.r 2 64, .r 7 64]} (by decide) (by decide +kernel)
  change (env base).code (base+61) = some ({mn := .s .mov, ops := [.r 2 64, .r 7 64]}, base+64) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

private theorem step64 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+64) :
    step (env base) u s = some (move s (base+69) 7 (loadWord s.mem (s.reg 4) 16), ⟨s.rip, s.reg 4+16, 8, false, [loadWord s.mem (s.reg 4) 16]⟩) := by
  have h := decoded_at base 64 5 {mn := .s .mov, ops := [.r 7 64, .mem {base := some 4, disp := 16, size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base+64) = some ({mn := .s .mov, ops := [.r 7 64, .mem {base := some 4, disp := 16, size := 8}]}, base+69) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4+16).toNat % 1 == 0) && true then
    some (move s (base+69) 7 (loadWord s.mem (s.reg 4) 16), ⟨s.rip, s.reg 4+16, 8, false, [loadWord s.mem (s.reg 4) 16]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem step69 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+69) :
    step (env base) u s = some (called s (base+(-34980)) (base+74), ⟨s.rip, s.reg 4-8, 8, true, []⟩) := by
  have h := decoded_at base 69 5 {mn := .s .call, ops := [.rel (-35054)]} (by decide) (by decide +kernel)
  change (env base).code (base+69) = some ({mn := .s .call, ops := [.rel (-35054)]}, base+74) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4-8).toNat % 1 == 0) && true then
    some (⟨setAll s.reg [(4,s.reg 4-8)], s.mem.write (s.reg 4-8) 8 [base+74], base+74+(-35054)⟩,
      ⟨s.rip,s.reg 4-8,8,true,[]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one, called, BitVec.add_assoc, setAll]

private theorem step74 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+74) :
    step (env base) u s = some (storeState s (base+79) 120 (s.reg 2), ⟨s.rip, s.reg 4+120, 8, true, []⟩) := by
  have h := decoded_at base 74 5 {mn := .s .mov, ops := [.mem {base := some 4, disp := 120, size := 8}, .r 2 64]} (by decide) (by decide +kernel)
  change (env base).code (base+74) = some ({mn := .s .mov, ops := [.mem {base := some 4, disp := 120, size := 8}, .r 2 64]}, base+79) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4+120).toNat % 1 == 0) && true then
    some (storeState s (base+79) 120 (s.reg 2), ⟨s.rip, s.reg 4+120, 8, true, []⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem step79 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+79) :
    step (env base) u s = some (storeState s (base+87) 128 (s.reg 6), ⟨s.rip, s.reg 4+128, 8, true, []⟩) := by
  have h := decoded_at base 79 8 {mn := .s .mov, ops := [.mem {base := some 4, disp := 128, size := 8}, .r 6 64]} (by decide) (by decide +kernel)
  change (env base).code (base+79) = some ({mn := .s .mov, ops := [.mem {base := some 4, disp := 128, size := 8}, .r 6 64]}, base+87) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4+128).toNat % 1 == 0) && true then
    some (storeState s (base+87) 128 (s.reg 6), ⟨s.rip, s.reg 4+128, 8, true, []⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem step87 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+87) :
    step (env base) u s = some (move s (base+90) 5 (s.reg 1), ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 87 3 {mn := .s .mov, ops := [.r 5 64, .r 1 64]} (by decide) (by decide +kernel)
  change (env base).code (base+87) = some ({mn := .s .mov, ops := [.r 5 64, .r 1 64]}, base+90) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

private theorem step90 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+90) :
    step (env base) u s = some (move s (base+93) 1 (s.reg 0), ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 90 3 {mn := .s .mov, ops := [.r 1 64, .r 0 64]} (by decide) (by decide +kernel)
  change (env base).code (base+90) = some ({mn := .s .mov, ops := [.r 1 64, .r 0 64]}, base+93) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

private theorem step93 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+93) :
    step (env base) u s = some (storeState s (base+98) 56 (s.reg 7), ⟨s.rip, s.reg 4+56, 8, true, []⟩) := by
  have h := decoded_at base 93 5 {mn := .s .mov, ops := [.mem {base := some 4, disp := 56, size := 8}, .r 7 64]} (by decide) (by decide +kernel)
  change (env base).code (base+93) = some ({mn := .s .mov, ops := [.mem {base := some 4, disp := 56, size := 8}, .r 7 64]}, base+98) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4+56).toNat % 1 == 0) && true then
    some (storeState s (base+98) 56 (s.reg 7), ⟨s.rip, s.reg 4+56, 8, true, []⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem step98 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+98) :
    step (env base) u s = some (storeState s (base+103) 64 (s.reg 8), ⟨s.rip, s.reg 4+64, 8, true, []⟩) := by
  have h := decoded_at base 98 5 {mn := .s .mov, ops := [.mem {base := some 4, disp := 64, size := 8}, .r 8 64]} (by decide) (by decide +kernel)
  change (env base).code (base+98) = some ({mn := .s .mov, ops := [.mem {base := some 4, disp := 64, size := 8}, .r 8 64]}, base+103) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4+64).toNat % 1 == 0) && true then
    some (storeState s (base+103) 64 (s.reg 8), ⟨s.rip, s.reg 4+64, 8, true, []⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem step103 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+103) :
    step (env base) u s = some (storeState s (base+108) 72 (s.reg 9), ⟨s.rip, s.reg 4+72, 8, true, []⟩) := by
  have h := decoded_at base 103 5 {mn := .s .mov, ops := [.mem {base := some 4, disp := 72, size := 8}, .r 9 64]} (by decide) (by decide +kernel)
  change (env base).code (base+103) = some ({mn := .s .mov, ops := [.mem {base := some 4, disp := 72, size := 8}, .r 9 64]}, base+108) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4+72).toNat % 1 == 0) && true then
    some (storeState s (base+108) 72 (s.reg 9), ⟨s.rip, s.reg 4+72, 8, true, []⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem step108 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+108) :
    step (env base) u s = some (compareState s (base+111) 32 (W.ext (s.reg 1) 0 32) 1, ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 108 3 {mn := .s .cmp, ops := [.r 1 32, .imm 1]} (by decide) (by decide +kernel)
  change (env base).code (base+108) = some ({mn := .s .cmp, ops := [.r 1 32, .imm 1]}, base+111) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

private theorem step111 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+111) :
    step (env base) u s = some ({s with rip := if s.reg 17 = 0 then base+279 else base+117}, ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 111 6 {mn := .s (.jcc .ne), ops := [.rel 162]} (by decide) (by decide +kernel)
  change (env base).code (base+111) = some ({mn := .s (.jcc .ne), ops := [.rel 162]}, base+117) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (⟨s.reg,s.mem,if W.ofBool (s.reg 17 = 0) = 0 then base+117 else base+117+162⟩,
    ⟨s.rip,0,0,false,[]⟩) : Option (State × Event)) = _
  by_cases z : s.reg 17 = 0 <;> simp [W.ofBool,z,BitVec.add_assoc]

private def entryRaw (base : W) (s : State) : State :=
  let t1 := move s (base+5) 11 (loadWord s.mem (s.reg 4) 56)
  let t2 := storeState t1 (base+13) 296 (t1.reg 11)
  let t3 := move t2 (base+18) 11 (loadWord t2.mem (t2.reg 4) 64)
  let t4 := storeState t3 (base+26) 304 (t3.reg 11)
  let t5 := move t4 (base+31) 11 (loadWord t4.mem (t4.reg 4) 72)
  let t6 := storeState t5 (base+39) 312 (t5.reg 11)
  let t7 := storeState t6 (base+43) 0 (t6.reg 3)
  let t8 := move t7 (base+51) 0 (t7.reg 4+296)
  let t9 := storeState t8 (base+56) 8 (t8.reg 0)
  let t10 := move t9 (base+61) 6 (loadWord t9.mem (t9.reg 4) 24)
  let t11 := move t10 (base+64) 2 (t10.reg 7)
  let t12 := move t11 (base+69) 7 (loadWord t11.mem (t11.reg 4) 16)
  called t12 (base+(-34980)) (base+74)

private def resumeRaw (base : W) (s : State) : State :=
  let t1 := storeState s (base+79) 120 (s.reg 2)
  let t2 := storeState t1 (base+87) 128 (t1.reg 6)
  let t3 := move t2 (base+90) 5 (t2.reg 1)
  let t4 := move t3 (base+93) 1 (t3.reg 0)
  let t5 := storeState t4 (base+98) 56 (t4.reg 7)
  let t6 := storeState t5 (base+103) 64 (t5.reg 8)
  let t7 := storeState t6 (base+108) 72 (t6.reg 9)
  let t8 := compareState t7 (base+111) 32 (W.ext (t7.reg 1) 0 32) 1
  {t8 with rip := if t8.reg 17 = 0 then base+279 else base+117}

def entryStores (s : State) : List W :=
  [s.reg 4+296,s.reg 4+304,s.reg 4+312,s.reg 4,s.reg 4+8,s.reg 4-8]
def entryReads (s : State) : List W :=
  [s.reg 4+56,s.reg 4+64,s.reg 4+72,s.reg 4+24,s.reg 4+16]
def resumeStores (s : State) : List W :=
  [s.reg 4+120,s.reg 4+128,s.reg 4+56,s.reg 4+64,s.reg 4+72]
def Access (reads stores : List W) (e : Event) : Prop :=
  (e.size = 0 ∧ e.isStore = false) ∨
    (e.size = 8 ∧ e.addr ∈ if e.isStore then stores else reads)
def Separate (base : W) (stores : List W) : Prop :=
  ∀ a ∈ stores, ∀ k < bs.length, 8 ≤ (base+BitVec.ofNat 64 k-a).toNat

private theorem misses (base : W) (reads stores : List W) (sep : Separate base stores)
    (e : Event) (h : Access reads stores e) : Isa.Link.Misses (ProcessorRun.image bs) base e := by
  intro stored k hk
  rcases h with ⟨_,no⟩ | ⟨size,addr⟩
  · simp [stored] at no
  · rw [stored] at addr
    rw [size]
    exact Nat.not_lt.mpr (sep e.addr addr k hk)

private theorem entry_run (base : W) (s : State) (pc : s.rip = base+0) :
    RunWith (Access (entryReads s) (entryStores s)) (env base) s (entryRaw base s) := by
  apply RunWith.trans (RunWith.one (fun u => step0 base _ u pc) (Or.inr ⟨rfl,List.Mem.head _⟩))
  apply RunWith.trans (RunWith.one (fun u => step5 base _ u rfl) (Or.inr ⟨rfl,List.Mem.head _⟩))
  apply RunWith.trans (RunWith.one (fun u => step13 base _ u rfl) (Or.inr ⟨rfl,List.Mem.tail _ (List.Mem.head _)⟩))
  apply RunWith.trans (RunWith.one (fun u => step18 base _ u rfl) (Or.inr ⟨rfl,List.Mem.tail _ (List.Mem.head _)⟩))
  apply RunWith.trans (RunWith.one (fun u => step26 base _ u rfl) (Or.inr ⟨rfl,List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩))
  apply RunWith.trans (RunWith.one (fun u => step31 base _ u rfl) (Or.inr ⟨rfl,List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩))
  apply RunWith.trans (RunWith.one (fun u => step39 base _ u rfl) (by simp [Access,entryStores,move,storeState]))
  apply RunWith.trans (RunWith.one (fun u => step43 base _ u rfl) (Or.inl ⟨rfl,rfl⟩))
  apply RunWith.trans (RunWith.one (fun u => step51 base _ u rfl) (Or.inr ⟨rfl,List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩))
  apply RunWith.trans (RunWith.one (fun u => step56 base _ u rfl) (Or.inr ⟨rfl,List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩))
  apply RunWith.trans (RunWith.one (fun u => step61 base _ u rfl) (Or.inl ⟨rfl,rfl⟩))
  apply RunWith.trans (RunWith.one (fun u => step64 base _ u rfl) (Or.inr ⟨rfl,List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩))
  exact (RunWith.one (fun u => step69 base _ u rfl) (Or.inr ⟨rfl,List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩))
private theorem resume_run (base : W) (s : State) (pc : s.rip = base+74) :
    RunWith (Access ([]) (resumeStores s)) (env base) s (resumeRaw base s) := by
  apply RunWith.trans (RunWith.one (fun u => step74 base _ u pc) (Or.inr ⟨rfl,List.Mem.head _⟩))
  apply RunWith.trans (RunWith.one (fun u => step79 base _ u rfl) (Or.inr ⟨rfl,List.Mem.tail _ (List.Mem.head _)⟩))
  apply RunWith.trans (RunWith.one (fun u => step87 base _ u rfl) (Or.inl ⟨rfl,rfl⟩))
  apply RunWith.trans (RunWith.one (fun u => step90 base _ u rfl) (Or.inl ⟨rfl,rfl⟩))
  apply RunWith.trans (RunWith.one (fun u => step93 base _ u rfl) (Or.inr ⟨rfl,List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩))
  apply RunWith.trans (RunWith.one (fun u => step98 base _ u rfl) (Or.inr ⟨rfl,List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩))
  apply RunWith.trans (RunWith.one (fun u => step103 base _ u rfl) (Or.inr ⟨rfl,List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩))
  apply RunWith.trans (RunWith.one (fun u => step108 base _ u rfl) (Or.inl ⟨rfl,rfl⟩))
  exact (RunWith.one (fun u => step111 base _ u rfl) (Or.inl ⟨rfl,rfl⟩))

-- The entry contract describes the original words, not loads from an
-- intermediate state. All six eight-byte writes are retained in order.
def entryMemory (base : W) (s : State) : Mem :=
  let sp := s.reg 4
  let m := storeWord s.mem sp 296 (loadWord s.mem sp 56)
  let m := storeWord m sp 304 (loadWord s.mem sp 64)
  let m := storeWord m sp 312 (loadWord s.mem sp 72)
  let m := storeWord m sp 0 (s.reg 3)
  let m := storeWord m sp 8 (sp+296)
  m.write (sp-8) 8 [base+74]

def entryState (base : W) (s : State) : State :=
  {reg := setAll s.reg [(0,s.reg 4+296),(2,s.reg 7),(4,s.reg 4-8),
      (6,loadWord s.mem (s.reg 4) 24),(7,loadWord s.mem (s.reg 4) 16),
      (11,loadWord s.mem (s.reg 4) 72)]
   mem := entryMemory base s
   rip := base+(-34980)}

private theorem entry_exact (base : W) (s : State) : entryRaw base s = entryState base s := by
  simp (maxSteps := 1000000) (disch := decide) [entryRaw,entryState,entryMemory,storeState,move,called,load_store,setAll]
  funext l
  by_cases h0 : l = 0 <;> by_cases h2 : l = 2 <;> by_cases h4 : l = 4 <;>
    by_cases h6 : l = 6 <;> by_cases h7 : l = 7 <;> by_cases h11 : l = 11 <;> simp_all

-- The continuation starts after the callee has returned. It makes no claim
-- about which entry state the callee returns, or whether the callee returns.
def resumeMemory (s : State) : Mem :=
  let sp := s.reg 4
  let m := storeWord s.mem sp 120 (s.reg 2)
  let m := storeWord m sp 128 (s.reg 6)
  let m := storeWord m sp 56 (s.reg 7)
  let m := storeWord m sp 64 (s.reg 8)
  storeWord m sp 72 (s.reg 9)

def resumeState (base : W) (s : State) : State :=
  let saved : State := {s with
    reg := setAll s.reg [(5,s.reg 1),(1,s.reg 0)]
    mem := resumeMemory s}
  {compareState saved (base+111) 32 (W.ext (s.reg 0) 0 32) 1 with
    rip := if (s.reg 0).toNat % 2^32 = 1 then base+117 else base+279}

private theorem resume_exact (base : W) (s : State) : resumeRaw base s = resumeState base s := by
  simp [resumeRaw,resumeState,resumeMemory,storeState,move,compareState,setAll,W.ofBool]
  congr 1
  apply propext
  simp only [W.ext,BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.shiftRight_zero]
  have := (s.reg 0).isLt
  constructor <;> intro h
  · have h' := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at h'
    change _ = 0 at h'
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    change _ = 0
    omega

-- Loaded-byte execution stops at the callee entry, after the hardware CALL.
theorem enters (base : W) (s : State) (u : Nat → Loc → W)
    (loaded : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base)
    (sep : Separate base (entryStores s)) :
    ∃ n es, runM X86.fetch Observer.standard n u s = some (entryState base s,es) ∧
      ∀ e ∈ es, Access (entryReads s) (entryStores s) e ∧ (ProcessorRun.image bs).Runs base e := by
  obtain ⟨n,es,ran,safe⟩ := entry_run base s (by simpa using pc) u
  refine ⟨n,es,?_,fun e he => ⟨safe e he,ProcessorRun.run_inside bs base Observer.standard n u s _ es ran e he⟩⟩
  rw [← entry_exact]
  exact ProcessorRun.run_loaded bs base Observer.standard n u s _ es loaded ran
    (fun e he => misses base _ _ sep e (safe e he))

-- Loaded-byte execution from the callee's return PC to either continuation.
theorem resumes (base : W) (s : State) (u : Nat → Loc → W)
    (loaded : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base+74)
    (sep : Separate base (resumeStores s)) :
    ∃ n es, runM X86.fetch Observer.standard n u s = some (resumeState base s,es) ∧
      ∀ e ∈ es, Access [] (resumeStores s) e ∧ (ProcessorRun.image bs).Runs base e := by
  obtain ⟨n,es,ran,safe⟩ := resume_run base s pc u
  refine ⟨n,es,?_,fun e he => ⟨safe e he,ProcessorRun.run_inside bs base Observer.standard n u s _ es ran e he⟩⟩
  rw [← resume_exact]
  exact ProcessorRun.run_loaded bs base Observer.standard n u s _ es loaded ran
    (fun e he => misses base _ _ sep e (safe e he))

-- Read back the words required by the callee and the resumed caller.
-- The disjoint stack offsets remain distinct even under modular addressing.
private theorem word_write_same (m : Mem) (p v : W) :
    (m.write p 8 [v]).word p 8 0 = v := by
  apply Isa.Abi.eq_of_bytes
  intro j hj
  have h := Isa.Abi.word_byte (m.write p 8 [v]) p 8 0 j hj (by simpa using hj)
  rw [← h]
  simp only [Mem.write,Nat.mul_zero,Nat.zero_add]
  have sub : p+BitVec.ofNat 64 j-p = BitVec.ofNat 64 j := by bv_omega
  rw [sub]
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),ite_eq_left hj]

private theorem load_store_same (m : Mem) (sp v : W) (off : Nat) :
    loadWord (storeWord m sp off v) sp off = v :=
  word_write_same _ _ _

private theorem read_return_write (m : Mem) (sp ret : W) (off : Nat) (room : off+16 ≤ 2^64) :
    loadWord (m.write (sp-8) 8 [ret]) sp off = loadWord m sp off := by
  have address : sp-8+BitVec.ofNat 64 (off+8) = sp+BitVec.ofNat 64 off := by
    rw [BitVec.ofNat_add]
    bv_omega
  have h := load_store m (sp-8) ret (off+8) 0 (by omega) (by decide) (by omega)
  simpa only [loadWord,storeWord,BitVec.add_zero,address] using h

section
attribute [local irreducible] Mem.word Mem.write

theorem entry_stack (base : W) (s : State) :
    let out := entryState base s
    out.mem.word (out.reg 4) 8 0 = base+74 ∧
    out.mem.word (out.reg 4+8) 8 0 = s.reg 3 ∧
    out.mem.word (out.reg 4+16) 8 0 = s.reg 4+296 ∧
    out.mem.word (s.reg 4+296) 8 0 = s.mem.word (s.reg 4+56) 8 0 ∧
    out.mem.word (s.reg 4+304) 8 0 = s.mem.word (s.reg 4+64) 8 0 ∧
    out.mem.word (s.reg 4+312) 8 0 = s.mem.word (s.reg 4+72) 8 0 := by
  change (entryMemory base s).word (s.reg 4-8) 8 0 = base+74 ∧
    (entryMemory base s).word (s.reg 4-8+8) 8 0 = s.reg 3 ∧
    (entryMemory base s).word (s.reg 4-8+16) 8 0 = s.reg 4+296 ∧
    (entryMemory base s).word (s.reg 4+296) 8 0 = loadWord s.mem (s.reg 4) 56 ∧
    (entryMemory base s).word (s.reg 4+304) 8 0 = loadWord s.mem (s.reg 4) 64 ∧
    (entryMemory base s).word (s.reg 4+312) 8 0 = loadWord s.mem (s.reg 4) 72
  rw [BitVec.sub_add_cancel,show s.reg 4-8+16 = s.reg 4+8 by bv_omega]
  constructor
  · unfold entryMemory
    exact word_write_same _ _ _
  · suffices h : loadWord (entryMemory base s) (s.reg 4) 0 = s.reg 3 ∧
      loadWord (entryMemory base s) (s.reg 4) 8 = s.reg 4+296 ∧
      loadWord (entryMemory base s) (s.reg 4) 296 = loadWord s.mem (s.reg 4) 56 ∧
      loadWord (entryMemory base s) (s.reg 4) 304 = loadWord s.mem (s.reg 4) 64 ∧
      loadWord (entryMemory base s) (s.reg 4) 312 = loadWord s.mem (s.reg 4) 72 by
      simpa [loadWord] using h
    simp (disch := decide) only [entryMemory,read_return_write,load_store,load_store_same, and_self]
theorem resume_stack (base : W) (s : State) :
    let out := resumeState base s
    out.mem.word (s.reg 4+120) 8 0 = s.reg 2 ∧
    out.mem.word (s.reg 4+128) 8 0 = s.reg 6 ∧
    out.mem.word (s.reg 4+56) 8 0 = s.reg 7 ∧
    out.mem.word (s.reg 4+64) 8 0 = s.reg 8 ∧
    out.mem.word (s.reg 4+72) 8 0 = s.reg 9 := by
  change loadWord (resumeMemory s) (s.reg 4) 120 = s.reg 2 ∧
    loadWord (resumeMemory s) (s.reg 4) 128 = s.reg 6 ∧
    loadWord (resumeMemory s) (s.reg 4) 56 = s.reg 7 ∧
    loadWord (resumeMemory s) (s.reg 4) 64 = s.reg 8 ∧
    loadWord (resumeMemory s) (s.reg 4) 72 = s.reg 9
  simp (disch := decide) only [resumeMemory,load_store,load_store_same,and_self]

end

#print axioms enters
#print axioms resumes
#print axioms entry_stack
#print axioms resume_stack
end ProcessorCall
