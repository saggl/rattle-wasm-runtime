-- SPDX-License-Identifier: Apache-2.0
import ProcessorRun
open Isa Isa.Core Isa.X86 Isa.X86.Dec
namespace RuntimeGlobal
open List (length)
abbrev Address := Nat × Nat
abbrev GlobalRef := Nat × Nat × Bool
def ltb (x y : Nat) := decide (x < y)
-- GLOBAL READ SPECIFICATION
end RuntimeGlobal

namespace ProcessorGlobal
open ProcessorRun (move compareState)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option Elab.async false

-- INPUTS

def bs : List Byte := globalRead.map (BitVec.ofNat 8)
def env (base : W) : Env := (ProcessorRun.codeEnv bs base).seenBy Observer.standard

private theorem decoded_at (base : W) (offset len : Nat) (i : Instr)
    (small : offset < 2^64) (dec : decode (bs.drop offset) = some (i, len)) :
    (env base).code (base + BitVec.ofNat 64 offset) =
      some (i.seenBy Observer.standard, base + BitVec.ofNat 64 (offset + len)) :=
  ProcessorRun.code_at bs base Observer.standard offset len i small dec

private theorem trunc (x : W) : W.ext x 0 64 = x := by
  simp only [W.ext, Nat.shiftRight_zero, Nat.mod_eq_of_lt x.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem load0 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 0) :
    step (env base) u s = some (move s (base + 5) 0 (s.mem.word (s.reg 4 + 16) 8 0), ⟨s.rip, s.reg 4 + 16, 8, false, [s.mem.word (s.reg 4 + 16) 8 0]⟩) := by
  have h := decoded_at base 0 5 {mn := .s .mov, ops := [.r 0 64, .mem {base := some 4, disp := 16, size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base + 0) = some ({mn := .s .mov, ops := [.r 0 64, .mem {base := some 4, disp := 16, size := 8}]}, base + 5) at h
  rw [step, pc, h]
  rw [← pc]
  change (if ((s.reg 4 + 16).toNat % 1 == 0) && true then
    some (move s (base + 5) 0 (s.mem.word (s.reg 4 + 16) 8 0), ⟨s.rip, s.reg 4 + 16, 8, false, [s.mem.word (s.reg 4 + 16) 8 0]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem load5 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 5) :
    step (env base) u s = some (move s (base + 10) 11 (s.mem.word (s.reg 4 + 112) 8 0), ⟨s.rip, s.reg 4 + 112, 8, false, [s.mem.word (s.reg 4 + 112) 8 0]⟩) := by
  have h := decoded_at base 5 5 {mn := .s .mov, ops := [.r 11 64, .mem {base := some 4, disp := 112, size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base + 5) = some ({mn := .s .mov, ops := [.r 11 64, .mem {base := some 4, disp := 112, size := 8}]}, base + 10) at h
  rw [step, pc, h]
  rw [← pc]
  change (if ((s.reg 4 + 112).toNat % 1 == 0) && true then
    some (move s (base + 10) 11 (s.mem.word (s.reg 4 + 112) 8 0), ⟨s.rip, s.reg 4 + 112, 8, false, [s.mem.word (s.reg 4 + 112) 8 0]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem load10 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 10) :
    step (env base) u s = some (move s (base + 18) 1 (s.mem.word (s.reg 11 * 8 + (s.reg 0 + 144)) 8 0), ⟨s.rip, s.reg 11 * 8 + (s.reg 0 + 144), 8, false, []⟩) := by
  have h := decoded_at base 10 8 {mn := .s .mov, ops := [.r 1 64, .mem {base := some 0, index := some (11,8), disp := 144, size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base + 10) = some ({mn := .s .mov, ops := [.r 1 64, .mem {base := some 0, index := some (11,8), disp := 144, size := 8}]}, base + 18) at h
  rw [step, pc, h]
  rw [← pc]
  change (if ((s.reg 11 * 8 + (s.reg 0 + 144)).toNat % 1 == 0) && true then
    some (move s (base + 18) 1 (s.mem.word (s.reg 11 * 8 + (s.reg 0 + 144)) 8 0), ⟨s.rip, s.reg 11 * 8 + (s.reg 0 + 144), 8, false, []⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem load18 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 18) :
    step (env base) u s = some (move s (base + 23) 0 (s.mem.word (s.reg 4 + 16) 8 0), ⟨s.rip, s.reg 4 + 16, 8, false, [s.mem.word (s.reg 4 + 16) 8 0]⟩) := by
  have h := decoded_at base 18 5 {mn := .s .mov, ops := [.r 0 64, .mem {base := some 4, disp := 16, size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base + 18) = some ({mn := .s .mov, ops := [.r 0 64, .mem {base := some 4, disp := 16, size := 8}]}, base + 23) at h
  rw [step, pc, h]
  rw [← pc]
  change (if ((s.reg 4 + 16).toNat % 1 == 0) && true then
    some (move s (base + 23) 0 (s.mem.word (s.reg 4 + 16) 8 0), ⟨s.rip, s.reg 4 + 16, 8, false, [s.mem.word (s.reg 4 + 16) 8 0]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem load23 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 23) :
    step (env base) u s = some (move s (base + 28) 11 (s.mem.word (s.reg 4 + 112) 8 0), ⟨s.rip, s.reg 4 + 112, 8, false, [s.mem.word (s.reg 4 + 112) 8 0]⟩) := by
  have h := decoded_at base 23 5 {mn := .s .mov, ops := [.r 11 64, .mem {base := some 4, disp := 112, size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base + 23) = some ({mn := .s .mov, ops := [.r 11 64, .mem {base := some 4, disp := 112, size := 8}]}, base + 28) at h
  rw [step, pc, h]
  rw [← pc]
  change (if ((s.reg 4 + 112).toNat % 1 == 0) && true then
    some (move s (base + 28) 11 (s.mem.word (s.reg 4 + 112) 8 0), ⟨s.rip, s.reg 4 + 112, 8, false, [s.mem.word (s.reg 4 + 112) 8 0]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem load28 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 28) :
    step (env base) u s = some (move s (base + 36) 2 (s.mem.word (s.reg 11 * 8 + (s.reg 0 + 160)) 8 0), ⟨s.rip, s.reg 11 * 8 + (s.reg 0 + 160), 8, false, []⟩) := by
  have h := decoded_at base 28 8 {mn := .s .mov, ops := [.r 2 64, .mem {base := some 0, index := some (11,8), disp := 160, size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base + 28) = some ({mn := .s .mov, ops := [.r 2 64, .mem {base := some 0, index := some (11,8), disp := 160, size := 8}]}, base + 36) at h
  rw [step, pc, h]
  rw [← pc]
  change (if ((s.reg 11 * 8 + (s.reg 0 + 160)).toNat % 1 == 0) && true then
    some (move s (base + 36) 2 (s.mem.word (s.reg 11 * 8 + (s.reg 0 + 160)) 8 0), ⟨s.rip, s.reg 11 * 8 + (s.reg 0 + 160), 8, false, []⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem load36 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 36) :
    step (env base) u s = some (move s (base + 40) 6 (s.mem.word (s.reg 3 + 32) 8 0), ⟨s.rip, s.reg 3 + 32, 8, false, [s.mem.word (s.reg 3 + 32) 8 0]⟩) := by
  have h := decoded_at base 36 4 {mn := .s .mov, ops := [.r 6 64, .mem {base := some 3, disp := 32, size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base + 36) = some ({mn := .s .mov, ops := [.r 6 64, .mem {base := some 3, disp := 32, size := 8}]}, base + 40) at h
  rw [step, pc, h]
  rw [← pc]
  change (if ((s.reg 3 + 32).toNat % 1 == 0) && true then
    some (move s (base + 40) 6 (s.mem.word (s.reg 3 + 32) 8 0), ⟨s.rip, s.reg 3 + 32, 8, false, [s.mem.word (s.reg 3 + 32) 8 0]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem load40 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 40) :
    step (env base) u s = some (move s (base + 44) 7 (s.mem.word (s.reg 3 + 48) 8 0), ⟨s.rip, s.reg 3 + 48, 8, false, [s.mem.word (s.reg 3 + 48) 8 0]⟩) := by
  have h := decoded_at base 40 4 {mn := .s .mov, ops := [.r 7 64, .mem {base := some 3, disp := 48, size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base + 40) = some ({mn := .s .mov, ops := [.r 7 64, .mem {base := some 3, disp := 48, size := 8}]}, base + 44) at h
  rw [step, pc, h]
  rw [← pc]
  change (if ((s.reg 3 + 48).toNat % 1 == 0) && true then
    some (move s (base + 44) 7 (s.mem.word (s.reg 3 + 48) 8 0), ⟨s.rip, s.reg 3 + 48, 8, false, [s.mem.word (s.reg 3 + 48) 8 0]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem load53 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 53) :
    step (env base) u s = some (move s (base + 57) 1 (s.mem.word (s.reg 5 * 8 + (s.reg 1 + 0)) 8 0), ⟨s.rip, s.reg 5 * 8 + (s.reg 1 + 0), 8, false, []⟩) := by
  have h := decoded_at base 53 4 {mn := .s .mov, ops := [.r 1 64, .mem {base := some 1, index := some (5,8), size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base + 53) = some ({mn := .s .mov, ops := [.r 1 64, .mem {base := some 1, index := some (5,8), size := 8}]}, base + 57) at h
  rw [step, pc, h]
  rw [← pc]
  change (if ((s.reg 5 * 8 + (s.reg 1 + 0)).toNat % 1 == 0) && true then
    some (move s (base + 57) 1 (s.mem.word (s.reg 5 * 8 + (s.reg 1 + 0)) 8 0), ⟨s.rip, s.reg 5 * 8 + (s.reg 1 + 0), 8, false, []⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem load62 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 62) :
    step (env base) u s = some (move s (base + 66) 13 (s.mem.word (s.reg 1 * 8 + (s.reg 6 + 0)) 8 0), ⟨s.rip, s.reg 1 * 8 + (s.reg 6 + 0), 8, false, []⟩) := by
  have h := decoded_at base 62 4 {mn := .s .mov, ops := [.r 13 64, .mem {base := some 6, index := some (1,8), size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base + 62) = some ({mn := .s .mov, ops := [.r 13 64, .mem {base := some 6, index := some (1,8), size := 8}]}, base + 66) at h
  rw [step, pc, h]
  rw [← pc]
  change (if ((s.reg 1 * 8 + (s.reg 6 + 0)).toNat % 1 == 0) && true then
    some (move s (base + 66) 13 (s.mem.word (s.reg 1 * 8 + (s.reg 6 + 0)) 8 0), ⟨s.rip, s.reg 1 * 8 + (s.reg 6 + 0), 8, false, []⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem cmp44 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 44) :
    step (env base) u s = some (compareState s (base + 47) 64 (s.reg 5) (s.reg 2),
      ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 44 3 {mn := .s .cmp, ops := [.r 5 64, .r 2 64]} (by decide) (by decide +kernel)
  change (env base).code (base + 44) = some ({mn := .s .cmp, ops := [.r 5 64, .r 2 64]}, base + 47) at h
  rw [step, pc, h]
  rw [← pc]
  change (some (⟨setAll s.reg [(16, Op.eval (.borrow 64) (s.reg 5) (s.reg 2) 0),
    (19, Op.eval (.ovfSub 64) (s.reg 5) (s.reg 2) 0),
    (17, W.ofBool (s.reg 5 - s.reg 2 = 0)), (18, W.ext (s.reg 5 - s.reg 2) 63 1)], s.mem, _⟩,
    ⟨s.rip, 0, 0, false, []⟩) : Option (State × Event)) = _
  simp only [compareState, trunc]

private theorem cmp57 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 57) :
    step (env base) u s = some (compareState s (base + 60) 64 (s.reg 1) (s.reg 7),
      ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 57 3 {mn := .s .cmp, ops := [.r 1 64, .r 7 64]} (by decide) (by decide +kernel)
  change (env base).code (base + 57) = some ({mn := .s .cmp, ops := [.r 1 64, .r 7 64]}, base + 60) at h
  rw [step, pc, h]
  rw [← pc]
  change (some (⟨setAll s.reg [(16, Op.eval (.borrow 64) (s.reg 1) (s.reg 7) 0),
    (19, Op.eval (.ovfSub 64) (s.reg 1) (s.reg 7) 0),
    (17, W.ofBool (s.reg 1 - s.reg 7 = 0)), (18, W.ext (s.reg 1 - s.reg 7) 63 1)], s.mem, _⟩,
    ⟨s.rip, 0, 0, false, []⟩) : Option (State × Event)) = _
  simp only [compareState, trunc]

private theorem jae47 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 47) :
    step (env base) u s = some ({s with rip := if s.reg 16 = 0 then base + 71 else base + 49},
      ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 47 2 {mn := .s (.jcc .ae), ops := [.rel 22]} (by decide) (by decide +kernel)
  change (env base).code (base + 47) = some ({mn := .s (.jcc .ae), ops := [.rel 22]}, base + 49) at h
  rw [step, pc, h]
  rw [← pc]
  change (some (⟨s.reg, s.mem, if W.ofBool (s.reg 16 = 0) = 0 then base + 49 else base + 49 + 22⟩,
    ⟨s.rip, 0, 0, false, []⟩) : Option (State × Event)) = _
  by_cases z : s.reg 16 = 0 <;> simp [W.ofBool, z, BitVec.add_assoc]

private theorem jae60 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 60) :
    step (env base) u s = some ({s with rip := if s.reg 16 = 0 then base + 71 else base + 62},
      ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 60 2 {mn := .s (.jcc .ae), ops := [.rel 9]} (by decide) (by decide +kernel)
  change (env base).code (base + 60) = some ({mn := .s (.jcc .ae), ops := [.rel 9]}, base + 62) at h
  rw [step, pc, h]
  rw [← pc]
  change (some (⟨s.reg, s.mem, if W.ofBool (s.reg 16 = 0) = 0 then base + 62 else base + 62 + 9⟩,
    ⟨s.rip, 0, 0, false, []⟩) : Option (State × Event)) = _
  by_cases z : s.reg 16 = 0 <;> simp [W.ofBool, z, BitVec.add_assoc]

private def shifted (s : State) (nx : W) : State :=
  let v := s.reg 5 <<< 1
  { s with rip := nx, reg := setAll s.reg [(5,v),
    (19, W.ext v 63 1 ^^^ W.ext (s.reg 5) 63 1), (16, W.ext (s.reg 5) 63 1),
    (17, W.ofBool (v = 0)), (18, W.ext v 63 1)] }

private theorem shl49 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 49) :
    step (env base) u s = some (shifted s (base + 53), ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 49 4 {mn := .s .shl, ops := [.r 5 64, .imm 1]} (by decide) (by decide +kernel)
  change (env base).code (base + 49) = some ({mn := .s .shl, ops := [.r 5 64, .imm 1]}, base + 53) at h
  rw [step, pc, h]
  rw [← pc]
  change (some (⟨setAll s.reg [(5, s.reg 5 <<< 1),
    (19, W.ext (s.reg 5 <<< 1) 63 1 ^^^ W.ext (s.reg 5) 63 1), (16, W.ext (s.reg 5) 63 1),
    (17, W.ofBool (s.reg 5 <<< 1 = 0)), (18, W.ext (s.reg 5 <<< 1) 63 1)], s.mem, _⟩,
    ⟨s.rip, 0, 0, false, []⟩) : Option (State × Event)) = _
  rfl

private theorem jmp66 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 66) :
    step (env base) u s = some ({s with rip := base + 233}, ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 66 5 {mn := .s .jmp, ops := [.rel 162]} (by decide) (by decide +kernel)
  change (env base).code (base + 66) = some ({mn := .s .jmp, ops := [.rel 162]}, base + 71) at h
  rw [step, pc, h]
  rw [← pc]
  change (some (⟨s.reg, s.mem, base + 71 + 162⟩, ⟨s.rip, 0, 0, false, []⟩) : Option (State × Event)) = _
  simp only [BitVec.add_assoc]
  rfl


private def prepared (base : W) (s : State) : State :=
  let a := move s (base+5) 0 (s.mem.word (s.reg 4+16) 8 0)
  let b := move a (base+10) 11 (a.mem.word (a.reg 4+112) 8 0)
  let c := move b (base+18) 1 (b.mem.word (b.reg 11*8+(b.reg 0+144)) 8 0)
  let d := move c (base+23) 0 (c.mem.word (c.reg 4+16) 8 0)
  let e := move d (base+28) 11 (d.mem.word (d.reg 4+112) 8 0)
  let f := move e (base+36) 2 (e.mem.word (e.reg 11*8+(e.reg 0+160)) 8 0)
  let g := move f (base+40) 6 (f.mem.word (f.reg 3+32) 8 0)
  let h := move g (base+44) 7 (g.mem.word (g.reg 3+48) 8 0)
  compareState h (base+47) 64 (h.reg 5) (h.reg 2)

def position (s : State) : W := s.mem.word (s.reg 4+112) 8 0 * 8 + s.mem.word (s.reg 4+16) 8 0
def refs (s : State) : W := s.mem.word (position s+144) 8 0
def count (s : State) : W := s.mem.word (position s+160) 8 0
def values (s : State) : W := s.mem.word (s.reg 3+32) 8 0
def size (s : State) : W := s.mem.word (s.reg 3+48) 8 0
def selected (s : State) : W := s.mem.word ((s.reg 5 <<< 1)*8+refs s) 8 0

def answer (s : State) : Option W :=
  if (s.reg 5).toNat < (count s).toNat then
    if (selected s).toNat < (size s).toNat then some (s.mem.word (selected s*8+values s) 8 0)
    else none
  else none

def ReadEvent (r : W → Prop) (e : Event) : Prop :=
  e.isStore = false ∧ (e.size = 0 ∨ e.size = 8 ∧ r e.addr)
abbrev ReadRun (r : W → Prop) := ProcessorRun.RunWith (ReadEvent r)

-- A conservative read set: the final two addresses are used only when their
-- preceding bounds checks succeed. Word arithmetic matches the processor.
def addresses (s : State) : List W :=
  [s.reg 4+16, s.reg 4+112, position s+144, position s+160,
    s.reg 3+32, s.reg 3+48, (s.reg 5 <<< 1)*8+refs s, selected s*8+values s]
def Footprint (s : State) : Event → Prop := ReadEvent (· ∈ addresses s)

private theorem prefix_run (r : W → Prop) (base : W) (s : State) (pc : s.rip = base)
    (stack16 : r (s.reg 4+16)) (stack112 : r (s.reg 4+112))
    (refPtr : r (position s+144)) (refLen : r (position s+160))
    (valPtr : r (s.reg 3+32)) (valLen : r (s.reg 3+48)) :
    ReadRun r (env base) s (prepared base s) := by
  apply ProcessorRun.RunWith.trans (ProcessorRun.RunWith.one (fun u => load0 base s u (by simpa using pc))
    ⟨rfl,Or.inr ⟨rfl,by simpa [position,move,shifted,setAll,BitVec.add_assoc] using stack16⟩⟩)
  apply ProcessorRun.RunWith.trans (ProcessorRun.RunWith.one (fun u => load5 base _ u rfl)
    ⟨rfl,Or.inr ⟨rfl,by simpa [position,move,shifted,setAll,BitVec.add_assoc] using stack112⟩⟩)
  apply ProcessorRun.RunWith.trans (ProcessorRun.RunWith.one (fun u => load10 base _ u rfl)
    ⟨rfl,Or.inr ⟨rfl,by simpa [position,move,shifted,setAll,BitVec.add_assoc] using refPtr⟩⟩)
  apply ProcessorRun.RunWith.trans (ProcessorRun.RunWith.one (fun u => load18 base _ u rfl)
    ⟨rfl,Or.inr ⟨rfl,by simpa [position,move,shifted,setAll,BitVec.add_assoc] using stack16⟩⟩)
  apply ProcessorRun.RunWith.trans (ProcessorRun.RunWith.one (fun u => load23 base _ u rfl)
    ⟨rfl,Or.inr ⟨rfl,by simpa [position,move,shifted,setAll,BitVec.add_assoc] using stack112⟩⟩)
  apply ProcessorRun.RunWith.trans (ProcessorRun.RunWith.one (fun u => load28 base _ u rfl)
    ⟨rfl,Or.inr ⟨rfl,by simpa [position,move,shifted,setAll,BitVec.add_assoc] using refLen⟩⟩)
  apply ProcessorRun.RunWith.trans (ProcessorRun.RunWith.one (fun u => load36 base _ u rfl)
    ⟨rfl,Or.inr ⟨rfl,by simpa [position,move,shifted,setAll,BitVec.add_assoc] using valPtr⟩⟩)
  apply ProcessorRun.RunWith.trans (ProcessorRun.RunWith.one (fun u => load40 base _ u rfl)
    ⟨rfl,Or.inr ⟨rfl,by simpa [position,move,shifted,setAll,BitVec.add_assoc] using valLen⟩⟩)
  exact ProcessorRun.RunWith.one (fun u => cmp44 base _ u rfl) ⟨rfl,Or.inl rfl⟩

private def indexed (base : W) (s : State) : State :=
  let a := shifted s (base+53)
  let b := move a (base+57) 1 (a.mem.word (a.reg 5*8+(a.reg 1+0)) 8 0)
  compareState b (base+60) 64 (b.reg 1) (b.reg 7)

private theorem index_run (r : W → Prop) (base : W) (s : State) (pc : s.rip = base+49)
    (refSlot : r ((s.reg 5 <<< 1)*8+s.reg 1)) :
    ReadRun r (env base) s (indexed base s) := by
  apply ProcessorRun.RunWith.trans (ProcessorRun.RunWith.one (fun u => shl49 base _ u pc) ⟨rfl,Or.inl rfl⟩)
  apply ProcessorRun.RunWith.trans (ProcessorRun.RunWith.one (fun u => load53 base _ u rfl)
    ⟨rfl,Or.inr ⟨rfl,by simpa [position,move,shifted,setAll,BitVec.add_assoc] using refSlot⟩⟩)
  exact ProcessorRun.RunWith.one (fun u => cmp57 base _ u rfl) ⟨rfl,Or.inl rfl⟩

private def success (base : W) (s : State) : State :=
  {move s (base+66) 13 (s.mem.word (s.reg 1*8+(s.reg 6+0)) 8 0) with rip := base+233}

private theorem success_run (r : W → Prop) (base : W) (s : State) (pc : s.rip = base+62)
    (valSlot : r (s.reg 1*8+s.reg 6)) :
    ReadRun r (env base) s (success base s) := by
  apply ProcessorRun.RunWith.trans (ProcessorRun.RunWith.one (fun u => load62 base _ u pc)
    ⟨rfl,Or.inr ⟨rfl,by simpa [position,move,shifted,setAll,BitVec.add_assoc] using valSlot⟩⟩)
  exact ProcessorRun.RunWith.one (fun u => jmp66 base _ u rfl) ⟨rfl,Or.inl rfl⟩

private theorem prefix_cf (base : W) (s : State) :
    (prepared base s).reg 16 = 0 ↔ ¬ (s.reg 5).toNat < (count s).toNat := by
  have small (x : W) : x.toNat % 2^64 = x.toNat := Nat.mod_eq_of_lt x.isLt
  simp [prepared, compareState, move, setAll, Op.eval, count, position,
    small, W.ofBool, BitVec.add_assoc]

private theorem index_cf (base : W) (s : State) :
    (indexed base {prepared base s with rip := base+49}).reg 16 = 0 ↔
      ¬ (selected s).toNat < (size s).toNat := by
  have small (x : W) : x.toNat % 2^64 = x.toNat := Nat.mod_eq_of_lt x.isLt
  simp [indexed, prepared, shifted, compareState, move, setAll, Op.eval,
    selected, refs, size, position, small, W.ofBool, BitVec.add_assoc]

private def output (base : W) (s : State) : State :=
  let t := prepared base s
  if t.reg 16 = 0 then {t with rip := base+71} else
  let v := indexed base {t with rip := base+49}
  if v.reg 16 = 0 then {v with rip := base+71} else
  success base {v with rip := base+62}

private theorem executed (base : W) (s : State) (pc : s.rip = base) :
    ProcessorRun.RunWith (Footprint s) (env base) s (output base s) := by
  apply (prefix_run (· ∈ addresses s) base s pc (by simp [addresses])
    (by simp [addresses]) (by simp [addresses]) (by simp [addresses])
    (by simp [addresses]) (by simp [addresses])).trans
  apply ProcessorRun.RunWith.trans
    (ProcessorRun.RunWith.one (fun u => jae47 base _ u rfl) ⟨rfl,Or.inl rfl⟩)
  dsimp only [output]
  split
  next h =>
    intro u
    exact ⟨0, [], rfl, by simp⟩
  next h =>
    have refSlot : ((prepared base s).reg 5 <<< 1)*8+(prepared base s).reg 1 ∈ addresses s := by
      simp [prepared,compareState,move,setAll,addresses,refs,position,BitVec.add_assoc]
    apply (index_run (· ∈ addresses s) base {prepared base s with rip := base+49} rfl refSlot).trans
    apply ProcessorRun.RunWith.trans
      (ProcessorRun.RunWith.one (fun u => jae60 base _ u rfl) ⟨rfl,Or.inl rfl⟩)
    split
    next h2 =>
      intro u
      exact ⟨0, [], rfl, by simp⟩
    next h2 =>
      have valSlot : (indexed base {prepared base s with rip := base+49}).reg 1*8+
          (indexed base {prepared base s with rip := base+49}).reg 6 ∈ addresses s := by
        simp [indexed,prepared,compareState,move,shifted,setAll,addresses,selected,refs,values,position,BitVec.add_assoc]
      simpa only [h2, ite_false] using success_run (· ∈ addresses s) base {indexed base {prepared base s with rip := base+49} with rip := base+62} rfl valSlot

private theorem output_answer (base : W) (s : State) :
    ((output base s).rip, (output base s).reg 13) =
      match answer s with
      | none => (base+71, s.reg 13)
      | some x => (base+233, x) := by
  dsimp only [output]
  split
  next h =>
    have outside := (prefix_cf base s).mp h
    rw [answer, ite_eq_right outside]
    simp [prepared, compareState, move, setAll]
  next h =>
    have inside : (s.reg 5).toNat < (count s).toNat := by
      have := mt (prefix_cf base s).mpr h
      omega
    rw [answer, ite_eq_left inside]
    split
    next h2 =>
      have outside := (index_cf base s).mp h2
      rw [ite_eq_right outside]
      simp [indexed, prepared, shifted, compareState, move, setAll]
    next h2 =>
      have valid : (selected s).toNat < (size s).toNat := by
        have := mt (index_cf base s).mpr h2
        omega
      rw [ite_eq_left valid]
      simp [success, indexed, prepared, shifted, compareState, move, setAll,
        selected, refs, values, position, BitVec.add_assoc]

private theorem output_frame (base : W) (s : State) (l : Loc)
    (outside : l ∉ [0,1,2,5,6,7,11,13,16,17,18,19]) :
    (output base s).reg l = s.reg l := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
  rcases outside with ⟨h0,h1,h2,h5,h6,h7,h11,h13,h16,h17,h18,h19⟩
  dsimp only [output]
  split
  · simp [prepared, compareState, move, setAll, h0,h1,h2,h6,h7,h11,h16,h17,h18,h19]
  · split <;> simp [success, indexed, prepared, shifted, compareState, move, setAll,
      h0,h1,h2,h5,h6,h7,h11,h13,h16,h17,h18,h19]

theorem traced (base : W) (s : State) (u : Nat → Loc → W)
    (loaded : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out, es) ∧
      (out.rip, out.reg 13) = (match answer s with
        | none => (base+71, s.reg 13)
        | some x => (base+233, x)) ∧ out.mem = s.mem ∧
      (∀ l, l ∉ [0,1,2,5,6,7,11,13,16,17,18,19] → out.reg l = s.reg l) ∧
      ∀ e ∈ es, Footprint s e ∧ (ProcessorRun.image bs).Runs base e := by
  obtain ⟨n, es, ran, readonly⟩ := executed base s pc u
  refine ⟨n, output base s, es, ProcessorRun.run_loaded bs base Observer.standard n u s _ es loaded ran ?_,
    output_answer base s, ?_, output_frame base s, fun e he => ⟨readonly e he,ProcessorRun.run_inside bs base Observer.standard n u s _ es ran e he⟩⟩
  · intro e he stored
    have := (readonly e he).1
    simp_all
  · dsimp only [output]
    split
    · rfl
    · split <;> rfl

theorem result (base : W) (s : State) (u : Nat → Loc → W)
    (loaded : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out, es) ∧
      (out.rip, out.reg 13) = (match answer s with
        | none => (base+71, s.reg 13)
        | some x => (base+233, x)) ∧ out.mem = s.mem ∧
      (∀ l, l ∉ [0,1,2,5,6,7,11,13,16,17,18,19] → out.reg l = s.reg l) ∧
      ∀ e ∈ es, e.isStore = false := by
  obtain ⟨n,out,es,ran,value,mem,frame,safe⟩ := traced base s u loaded pc
  exact ⟨n,out,es,ran,value,mem,frame,fun e he => (safe e he).1.1⟩

#print axioms result

-- Layout describes the bytes already in memory. The reference metadata is
-- retained in the specification; only each reference's global index is read.
structure Layout (s : State) (rs : List (W × Nat × Bool)) (vs : List W) : Prop where
  refs_length : rs.length < 2^64
  refs_size : count s = BitVec.ofNat 64 rs.length
  refs_slots : ∀ i g, rs[i]? = some g →
    s.mem.word (refs s + BitVec.ofNat 64 (16*i)) 8 0 = g.1
  values_length : vs.length < 2^64
  values_size : size s = BitVec.ofNat 64 vs.length
  values_slots : ∀ i x, vs[i]? = some x →
    s.mem.word (values s + BitVec.ofNat 64 (8*i)) 8 0 = x

private theorem specification (s : State) (rs : List (W × Nat × Bool)) (vs : List W)
    (data : Layout s rs vs) :
    (answer s).map BitVec.toNat = RuntimeGlobal.read_global
      (rs.map fun g => (g.1.toNat, g.2)) (vs.map BitVec.toNat) (s.reg 5).toNat := by
  have n : (count s).toNat = rs.length := by
    rw [data.refs_size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt data.refs_length]
  have m : (size s).toNat = vs.length := by
    rw [data.values_size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt data.values_length]
  cases found : rs[(s.reg 5).toNat]? with
  | none =>
    have outside := List.getElem?_eq_none_iff.mp found
    simp [answer, n, Nat.not_lt.mpr outside, RuntimeGlobal.read_global,
      RuntimeGlobal.at_index, RuntimeGlobal.ltb]
  | some g =>
    have inside := (List.getElem?_eq_some_iff.mp found).choose
    have slot : (s.reg 5 <<< 1)*8+refs s = refs s+BitVec.ofNat 64 (16*(s.reg 5).toNat) := by
      rw [← BitVec.mul_twoPow_eq_shiftLeft]
      change (s.reg 5*2)*8+refs s = _
      rw [BitVec.mul_assoc, BitVec.ofNat_mul]
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [BitVec.mul_comm, BitVec.add_comm]
      rfl
    have selected_eq : selected s = g.1 := by
      rw [selected, slot, data.refs_slots _ _ found]
    simp only [answer, n, inside, ite_true, selected_eq, m,
      RuntimeGlobal.read_global, RuntimeGlobal.at_index, RuntimeGlobal.ltb,
      List.length_map, decide_true, Bool.cond_true, List.getElem?_map, found, Option.map_some]
    cases hit : vs[g.1.toNat]? with
    | none =>
      have outside := List.getElem?_eq_none_iff.mp hit
      simp [Nat.not_lt.mpr outside]
    | some x =>
      have valid := (List.getElem?_eq_some_iff.mp hit).choose
      have address : g.1*8+values s = values s+BitVec.ofNat 64 (8*g.1.toNat) := by
        rw [BitVec.ofNat_mul]
        simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rw [BitVec.mul_comm, BitVec.add_comm]
        rfl
      simp only [valid, ite_true, decide_true, Bool.cond_true, Option.map_some]
      rw [address, data.values_slots _ _ hit]

theorem traced_reads (base : W) (s : State) (rs : List (W × Nat × Bool)) (vs : List W)
    (u : Nat → Loc → W) (loaded : (ProcessorRun.image bs).In base s.mem)
    (pc : s.rip = base) (data : Layout s rs vs) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out, es) ∧
      (out.rip, (out.reg 13).toNat) =
        (match RuntimeGlobal.read_global (rs.map fun g => (g.1.toNat, g.2))
          (vs.map BitVec.toNat) (s.reg 5).toNat with
        | none => (base+71, (s.reg 13).toNat)
        | some x => (base+233, x)) ∧ out.mem = s.mem ∧
      (∀ l, l ∉ [0,1,2,5,6,7,11,13,16,17,18,19] → out.reg l = s.reg l) ∧
      ∀ e ∈ es, Footprint s e ∧ (ProcessorRun.image bs).Runs base e := by
  obtain ⟨n,out,es,ran,value,mem,frame,readonly⟩ := traced base s u loaded pc
  refine ⟨n,out,es,ran,?_,mem,frame,readonly⟩
  have h := congrArg (fun p : W × W => (p.1,p.2.toNat)) value
  rw [← specification s rs vs data]
  cases a : answer s <;> simpa [a] using h

theorem reads (base : W) (s : State) (rs : List (W × Nat × Bool)) (vs : List W)
    (u : Nat → Loc → W) (loaded : (ProcessorRun.image bs).In base s.mem)
    (pc : s.rip = base) (data : Layout s rs vs) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out, es) ∧
      (out.rip, (out.reg 13).toNat) =
        (match RuntimeGlobal.read_global (rs.map fun g => (g.1.toNat, g.2))
          (vs.map BitVec.toNat) (s.reg 5).toNat with
        | none => (base+71, (s.reg 13).toNat)
        | some x => (base+233, x)) ∧ out.mem = s.mem ∧
      (∀ l, l ∉ [0,1,2,5,6,7,11,13,16,17,18,19] → out.reg l = s.reg l) ∧
      ∀ e ∈ es, e.isStore = false := by
  obtain ⟨n,out,es,ran,value,mem,frame,safe⟩ := traced_reads base s rs vs u loaded pc data
  exact ⟨n,out,es,ran,value,mem,frame,fun e he => (safe e he).1.1⟩

#print axioms traced
#print axioms traced_reads
#print axioms reads

end ProcessorGlobal
