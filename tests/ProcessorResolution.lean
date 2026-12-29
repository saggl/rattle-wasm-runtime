-- SPDX-License-Identifier: Apache-2.0
import ProcessorRun
open Isa Isa.Core Isa.X86 Isa.X86.Dec
namespace RuntimeResolution
open List (length)
abbrev Address := Nat × Nat
def ltb (x y : Nat) := decide (x < y)
-- FUNCTION ADDRESS SPECIFICATION
end RuntimeResolution

namespace ProcessorResolution
open ProcessorRun (move compareState)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option Elab.async false

-- INPUTS

def bs : List Byte := address.map (BitVec.ofNat 8)
def env (base : W) : Env := (ProcessorRun.codeEnv bs base).seenBy Observer.standard

private theorem decoded_at (base : W) (offset len : Nat) (i : Instr)
    (small : offset < 2^64) (dec : decode (bs.drop offset) = some (i, len)) :
    (env base).code (base + BitVec.ofNat 64 offset) =
      some (i.seenBy Observer.standard, base + BitVec.ofNat 64 (offset + len)) :=
  ProcessorRun.code_at bs base Observer.standard offset len i small dec

private theorem trunc (x : W) : W.ext x 0 64 = x := by
  simp only [W.ext, Nat.shiftRight_zero, Nat.mod_eq_of_lt x.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem load0 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 0) :
    step (env base) u s = some (move s (base + 5) 0 (s.mem.word (s.reg 4 + 16) 8 0),
      ⟨s.rip, s.reg 4 + 16, 8, false, [s.mem.word (s.reg 4 + 16) 8 0]⟩) := by
  have h := decoded_at base 0 5 {mn := .s .mov, ops := [.r 0 64, .mem {base := some 4, disp := 16, size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base + 0) = some ({mn := .s .mov, ops := [.r 0 64, .mem {base := some 4, disp := 16, size := 8}]}, base + 5) at h
  rw [step, pc, h]
  rw [← pc]
  change (if ((s.reg 4 + 16).toNat % 1 == 0) && true then
    some (move s (base + 5) 0 (s.mem.word (s.reg 4 + 16) 8 0),
      ⟨s.rip, s.reg 4 + 16, 8, false, [s.mem.word (s.reg 4 + 16) 8 0]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem load5 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 5) :
    step (env base) u s = some (move s (base + 10) 11 (s.mem.word (s.reg 4 + 112) 8 0),
      ⟨s.rip, s.reg 4 + 112, 8, false, [s.mem.word (s.reg 4 + 112) 8 0]⟩) := by
  have h := decoded_at base 5 5 {mn := .s .mov, ops := [.r 11 64, .mem {base := some 4, disp := 112, size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base + 5) = some ({mn := .s .mov, ops := [.r 11 64, .mem {base := some 4, disp := 112, size := 8}]}, base + 10) at h
  rw [step, pc, h]
  rw [← pc]
  change (if ((s.reg 4 + 112).toNat % 1 == 0) && true then
    some (move s (base + 10) 11 (s.mem.word (s.reg 4 + 112) 8 0),
      ⟨s.rip, s.reg 4 + 112, 8, false, [s.mem.word (s.reg 4 + 112) 8 0]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem load10 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 10) :
    step (env base) u s = some (move s (base + 15) 1 (s.mem.word (s.reg 11 * 8 + (s.reg 0 + 120)) 8 0),
      ⟨s.rip, s.reg 11 * 8 + (s.reg 0 + 120), 8, false, []⟩) := by
  have h := decoded_at base 10 5 {mn := .s .mov, ops := [.r 1 64, .mem {base := some 0, index := some (11,8), disp := 120, size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base + 10) = some ({mn := .s .mov, ops := [.r 1 64, .mem {base := some 0, index := some (11,8), disp := 120, size := 8}]}, base + 15) at h
  rw [step, pc, h]
  rw [← pc]
  change (if ((s.reg 11 * 8 + (s.reg 0 + 120)).toNat % 1 == 0) && true then
    some (move s (base + 15) 1 (s.mem.word (s.reg 11 * 8 + (s.reg 0 + 120)) 8 0),
      ⟨s.rip, s.reg 11 * 8 + (s.reg 0 + 120), 8, false, []⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem load15 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 15) :
    step (env base) u s = some (move s (base + 20) 0 (s.mem.word (s.reg 4 + 16) 8 0),
      ⟨s.rip, s.reg 4 + 16, 8, false, [s.mem.word (s.reg 4 + 16) 8 0]⟩) := by
  have h := decoded_at base 15 5 {mn := .s .mov, ops := [.r 0 64, .mem {base := some 4, disp := 16, size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base + 15) = some ({mn := .s .mov, ops := [.r 0 64, .mem {base := some 4, disp := 16, size := 8}]}, base + 20) at h
  rw [step, pc, h]
  rw [← pc]
  change (if ((s.reg 4 + 16).toNat % 1 == 0) && true then
    some (move s (base + 20) 0 (s.mem.word (s.reg 4 + 16) 8 0),
      ⟨s.rip, s.reg 4 + 16, 8, false, [s.mem.word (s.reg 4 + 16) 8 0]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem load20 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 20) :
    step (env base) u s = some (move s (base + 25) 11 (s.mem.word (s.reg 4 + 112) 8 0),
      ⟨s.rip, s.reg 4 + 112, 8, false, [s.mem.word (s.reg 4 + 112) 8 0]⟩) := by
  have h := decoded_at base 20 5 {mn := .s .mov, ops := [.r 11 64, .mem {base := some 4, disp := 112, size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base + 20) = some ({mn := .s .mov, ops := [.r 11 64, .mem {base := some 4, disp := 112, size := 8}]}, base + 25) at h
  rw [step, pc, h]
  rw [← pc]
  change (if ((s.reg 4 + 112).toNat % 1 == 0) && true then
    some (move s (base + 25) 11 (s.mem.word (s.reg 4 + 112) 8 0),
      ⟨s.rip, s.reg 4 + 112, 8, false, [s.mem.word (s.reg 4 + 112) 8 0]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem load25 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 25) :
    step (env base) u s = some (move s (base + 33) 2 (s.mem.word (s.reg 11 * 8 + (s.reg 0 + 136)) 8 0),
      ⟨s.rip, s.reg 11 * 8 + (s.reg 0 + 136), 8, false, []⟩) := by
  have h := decoded_at base 25 8 {mn := .s .mov, ops := [.r 2 64, .mem {base := some 0, index := some (11,8), disp := 136, size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base + 25) = some ({mn := .s .mov, ops := [.r 2 64, .mem {base := some 0, index := some (11,8), disp := 136, size := 8}]}, base + 33) at h
  rw [step, pc, h]
  rw [← pc]
  change (if ((s.reg 11 * 8 + (s.reg 0 + 136)).toNat % 1 == 0) && true then
    some (move s (base + 33) 2 (s.mem.word (s.reg 11 * 8 + (s.reg 0 + 136)) 8 0),
      ⟨s.rip, s.reg 11 * 8 + (s.reg 0 + 136), 8, false, []⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem load45 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 45) :
    step (env base) u s = some (move s (base + 49) 7 (s.mem.word (s.reg 6 * 8 + (s.reg 1 + 0)) 8 0),
      ⟨s.rip, s.reg 6 * 8 + (s.reg 1 + 0), 8, false, []⟩) := by
  have h := decoded_at base 45 4 {mn := .s .mov, ops := [.r 7 64, .mem {base := some 1, index := some (6,8), size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base + 45) = some ({mn := .s .mov, ops := [.r 7 64, .mem {base := some 1, index := some (6,8), size := 8}]}, base + 49) at h
  rw [step, pc, h]
  rw [← pc]
  change (if ((s.reg 6 * 8 + (s.reg 1 + 0)).toNat % 1 == 0) && true then
    some (move s (base + 49) 7 (s.mem.word (s.reg 6 * 8 + (s.reg 1 + 0)) 8 0),
      ⟨s.rip, s.reg 6 * 8 + (s.reg 1 + 0), 8, false, []⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem load49 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 49) :
    step (env base) u s = some (move s (base + 54) 1 (s.mem.word (s.reg 6 * 8 + (s.reg 1 + 8)) 8 0),
      ⟨s.rip, s.reg 6 * 8 + (s.reg 1 + 8), 8, false, []⟩) := by
  have h := decoded_at base 49 5 {mn := .s .mov, ops := [.r 1 64, .mem {base := some 1, index := some (6,8), disp := 8, size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base + 49) = some ({mn := .s .mov, ops := [.r 1 64, .mem {base := some 1, index := some (6,8), disp := 8, size := 8}]}, base + 54) at h
  rw [step, pc, h]
  rw [← pc]
  change (if ((s.reg 6 * 8 + (s.reg 1 + 8)).toNat % 1 == 0) && true then
    some (move s (base + 54) 1 (s.mem.word (s.reg 6 * 8 + (s.reg 1 + 8)) 8 0),
      ⟨s.rip, s.reg 6 * 8 + (s.reg 1 + 8), 8, false, []⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem mov38 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 38) :
    step (env base) u s = some (move s (base + 41) 6 (s.reg 5), ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 38 3 {mn := .s .mov, ops := [.r 6 64, .r 5 64]} (by decide) (by decide +kernel)
  change (env base).code (base + 38) = some ({mn := .s .mov, ops := [.r 6 64, .r 5 64]}, base + 41) at h
  rw [step, pc, h]
  rw [← pc]
  rfl

private theorem mov56 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 56) :
    step (env base) u s = some (move s (base + 59) 1 (s.reg 5), ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 56 3 {mn := .s .mov, ops := [.r 1 64, .r 5 64]} (by decide) (by decide +kernel)
  change (env base).code (base + 56) = some ({mn := .s .mov, ops := [.r 1 64, .r 5 64]}, base + 59) at h
  rw [step, pc, h]
  rw [← pc]
  rfl

private theorem mov62 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 62) :
    step (env base) u s = some (move s (base + 65) 7 (s.reg 13), ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 62 3 {mn := .s .mov, ops := [.r 7 64, .r 13 64]} (by decide) (by decide +kernel)
  change (env base).code (base + 62) = some ({mn := .s .mov, ops := [.r 7 64, .r 13 64]}, base + 65) at h
  rw [step, pc, h]
  rw [← pc]
  rfl

private theorem cmp33 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 33) :
    step (env base) u s = some (compareState s (base + 36) 64 (s.reg 5) (s.reg 2),
      ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 33 3 {mn := .s .cmp, ops := [.r 5 64, .r 2 64]} (by decide) (by decide +kernel)
  change (env base).code (base + 33) = some ({mn := .s .cmp, ops := [.r 5 64, .r 2 64]}, base + 36) at h
  rw [step, pc, h]
  rw [← pc]
  change (some (⟨setAll s.reg [(16, Op.eval (.borrow 64) (s.reg 5) (s.reg 2) 0),
    (19, Op.eval (.ovfSub 64) (s.reg 5) (s.reg 2) 0),
    (17, W.ofBool (s.reg 5 - s.reg 2 = 0)), (18, W.ext (s.reg 5 - s.reg 2) 63 1)], s.mem, _⟩,
    ⟨s.rip, 0, 0, false, []⟩) : Option (State × Event)) = _
  simp only [compareState, trunc]

private theorem jae36 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 36) :
    step (env base) u s = some ({s with rip := if s.reg 16 = 0 then base + 56 else base + 38},
      ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 36 2 {mn := .s (.jcc .ae), ops := [.rel 18]} (by decide) (by decide +kernel)
  change (env base).code (base + 36) = some ({mn := .s (.jcc .ae), ops := [.rel 18]}, base + 38) at h
  rw [step, pc, h]
  rw [← pc]
  change (some (⟨s.reg, s.mem, if W.ofBool (s.reg 16 = 0) = 0 then base + 38 else base + 38 + 18⟩,
    ⟨s.rip, 0, 0, false, []⟩) : Option (State × Event)) = _
  by_cases z : s.reg 16 = 0 <;> simp [W.ofBool, z, BitVec.add_assoc]

private def shifted (s : State) (nx : W) : State :=
  let v := s.reg 6 <<< 1
  { s with rip := nx, reg := setAll s.reg [(6,v),
    (19, W.ext v 63 1 ^^^ W.ext (s.reg 6) 63 1), (16, W.ext (s.reg 6) 63 1),
    (17, W.ofBool (v = 0)), (18, W.ext v 63 1)] }

private theorem shl41 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 41) :
    step (env base) u s = some (shifted s (base + 45), ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 41 4 {mn := .s .shl, ops := [.r 6 64, .imm 1]} (by decide) (by decide +kernel)
  change (env base).code (base + 41) = some ({mn := .s .shl, ops := [.r 6 64, .imm 1]}, base + 45) at h
  rw [step, pc, h]
  rw [← pc]
  change (some (⟨setAll s.reg [(6, s.reg 6 <<< 1),
    (19, W.ext (s.reg 6 <<< 1) 63 1 ^^^ W.ext (s.reg 6) 63 1), (16, W.ext (s.reg 6) 63 1),
    (17, W.ofBool (s.reg 6 <<< 1 = 0)), (18, W.ext (s.reg 6 <<< 1) 63 1)], s.mem, _⟩,
    ⟨s.rip, 0, 0, false, []⟩) : Option (State × Event)) = _
  rfl

private theorem jmp54 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 54) :
    step (env base) u s = some ({s with rip := base + 65}, ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 54 2 {mn := .s .jmp, ops := [.rel 9]} (by decide) (by decide +kernel)
  change (env base).code (base + 54) = some ({mn := .s .jmp, ops := [.rel 9]}, base + 56) at h
  rw [step, pc, h]
  rw [← pc]
  change (some (⟨s.reg, s.mem, base + 56 + 9⟩, ⟨s.rip, 0, 0, false, []⟩) : Option (State × Event)) = _
  simp only [BitVec.add_assoc]
  rfl

private theorem sub59 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 59) :
    step (env base) u s = some
      (move (compareState s (base + 62) 64 (s.reg 1) (s.reg 2)) (base + 62) 1 (s.reg 1 - s.reg 2),
        ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 59 3 {mn := .s .sub, ops := [.r 1 64, .r 2 64]} (by decide) (by decide +kernel)
  change (env base).code (base + 59) = some ({mn := .s .sub, ops := [.r 1 64, .r 2 64]}, base + 62) at h
  rw [step, pc, h]
  rw [← pc]
  change (some (⟨setAll s.reg [(1, s.reg 1 - s.reg 2),
    (16, Op.eval (.borrow 64) (s.reg 1) (s.reg 2) 0), (19, Op.eval (.ovfSub 64) (s.reg 1) (s.reg 2) 0),
    (17, W.ofBool (s.reg 1 - s.reg 2 = 0)), (18, W.ext (s.reg 1 - s.reg 2) 63 1)], s.mem, _⟩,
    ⟨s.rip, 0, 0, false, []⟩) : Option (State × Event)) = _
  simp only [compareState, trunc, move, setAll]
  congr 3
  funext l
  by_cases h : l = 1 <;> simp [h]

private def prepared (base : W) (s : State) : State :=
  let a := move s (base+5) 0 (s.mem.word (s.reg 4+16) 8 0)
  let b := move a (base+10) 11 (a.mem.word (a.reg 4+112) 8 0)
  let c := move b (base+15) 1 (b.mem.word (b.reg 11*8+(b.reg 0+120)) 8 0)
  let d := move c (base+20) 0 (c.mem.word (c.reg 4+16) 8 0)
  let e := move d (base+25) 11 (d.mem.word (d.reg 4+112) 8 0)
  let f := move e (base+33) 2 (e.mem.word (e.reg 11*8+(e.reg 0+136)) 8 0)
  compareState f (base+36) 64 (f.reg 5) (f.reg 2)

-- The inputs are the live wrapper registers and its two stack slots. Arithmetic
-- here is modular, matching the processor; a layout proof must rule out wrapping.
def position (s : State) : W := s.mem.word (s.reg 4+112) 8 0 * 8 + s.mem.word (s.reg 4+16) 8 0
def count (s : State) : W := s.mem.word (position s+136) 8 0
def table (s : State) : W := s.mem.word (position s+120) 8 0
def answer (s : State) : W × W :=
  if (s.reg 5).toNat < (count s).toNat then
    let slot := (s.reg 5 <<< 1)*8+table s
    (s.mem.word slot 8 0, s.mem.word (slot+8) 8 0)
  else (s.reg 13, s.reg 5-count s)

def ReadEvent (r : W → Prop) (e : Event) : Prop :=
  e.isStore = false ∧ (e.size = 0 ∨ e.size = 8 ∧ r e.addr)
abbrev ReadRun (r : W → Prop) := ProcessorRun.RunWith (ReadEvent r)

-- A conservative read set: the final two addresses are used only on the
-- imported-function path. Word arithmetic matches the processor.
def addresses (s : State) : List W :=
  [s.reg 4+16, s.reg 4+112, position s+120, position s+136,
    (s.reg 5 <<< 1)*8+table s, (s.reg 5 <<< 1)*8+table s+8]
def Footprint (s : State) : Event → Prop := ReadEvent (· ∈ addresses s)

private theorem prefix_run (r : W → Prop) (base : W) (s : State) (pc : s.rip = base)
    (stack16 : r (s.reg 4+16)) (stack112 : r (s.reg 4+112))
    (ptr : r (position s+120)) (len : r (position s+136)) :
    ReadRun r (env base) s (prepared base s) := by
  apply ProcessorRun.RunWith.trans (ProcessorRun.RunWith.one (fun u => load0 base s u (by simpa using pc))
    ⟨rfl,Or.inr ⟨rfl,by simpa [position,move,shifted,setAll,BitVec.add_assoc] using stack16⟩⟩)
  apply ProcessorRun.RunWith.trans (ProcessorRun.RunWith.one (fun u => load5 base _ u rfl)
    ⟨rfl,Or.inr ⟨rfl,by simpa [position,move,shifted,setAll,BitVec.add_assoc] using stack112⟩⟩)
  apply ProcessorRun.RunWith.trans (ProcessorRun.RunWith.one (fun u => load10 base _ u rfl)
    ⟨rfl,Or.inr ⟨rfl,by simpa [position,move,shifted,setAll,BitVec.add_assoc] using ptr⟩⟩)
  apply ProcessorRun.RunWith.trans (ProcessorRun.RunWith.one (fun u => load15 base _ u rfl)
    ⟨rfl,Or.inr ⟨rfl,by simpa [position,move,shifted,setAll,BitVec.add_assoc] using stack16⟩⟩)
  apply ProcessorRun.RunWith.trans (ProcessorRun.RunWith.one (fun u => load20 base _ u rfl)
    ⟨rfl,Or.inr ⟨rfl,by simpa [position,move,shifted,setAll,BitVec.add_assoc] using stack112⟩⟩)
  apply ProcessorRun.RunWith.trans (ProcessorRun.RunWith.one (fun u => load25 base _ u rfl)
    ⟨rfl,Or.inr ⟨rfl,by simpa [position,move,shifted,setAll,BitVec.add_assoc] using len⟩⟩)
  exact ProcessorRun.RunWith.one (fun u => cmp33 base _ u rfl) ⟨rfl,Or.inl rfl⟩

private def imported (base : W) (s : State) : State :=
  let a := move s (base+41) 6 (s.reg 5)
  let b := shifted a (base+45)
  let c := move b (base+49) 7 (b.mem.word (b.reg 6*8+(b.reg 1+0)) 8 0)
  let d := move c (base+54) 1 (c.mem.word (c.reg 6*8+(c.reg 1+8)) 8 0)
  { d with rip := base+65 }

private theorem imported_run (r : W → Prop) (base : W) (s : State) (pc : s.rip = base+38)
    (owner : r ((s.reg 5 <<< 1)*8+s.reg 1))
    (localId : r ((s.reg 5 <<< 1)*8+s.reg 1+8)) :
    ReadRun r (env base) s (imported base s) := by
  apply ProcessorRun.RunWith.trans (ProcessorRun.RunWith.one (fun u => mov38 base s u pc) ⟨rfl,Or.inl rfl⟩)
  apply ProcessorRun.RunWith.trans (ProcessorRun.RunWith.one (fun u => shl41 base _ u rfl) ⟨rfl,Or.inl rfl⟩)
  apply ProcessorRun.RunWith.trans (ProcessorRun.RunWith.one (fun u => load45 base _ u rfl)
    ⟨rfl,Or.inr ⟨rfl,by simpa [position,move,shifted,setAll,BitVec.add_assoc] using owner⟩⟩)
  apply ProcessorRun.RunWith.trans (ProcessorRun.RunWith.one (fun u => load49 base _ u rfl)
    ⟨rfl,Or.inr ⟨rfl,by simpa [position,move,shifted,setAll,BitVec.add_assoc] using localId⟩⟩)
  exact ProcessorRun.RunWith.one (fun u => jmp54 base _ u rfl) ⟨rfl,Or.inl rfl⟩

private def localAddress (base : W) (s : State) : State :=
  let a := move s (base+59) 1 (s.reg 5)
  let b := move (compareState a (base+62) 64 (a.reg 1) (a.reg 2)) (base+62) 1 (a.reg 1-a.reg 2)
  move b (base+65) 7 (b.reg 13)

private theorem local_run (r : W → Prop) (base : W) (s : State) (pc : s.rip = base+56) :
    ReadRun r (env base) s (localAddress base s) := by
  apply ProcessorRun.RunWith.trans (ProcessorRun.RunWith.one (fun u => mov56 base s u pc) ⟨rfl,Or.inl rfl⟩)
  apply ProcessorRun.RunWith.trans (ProcessorRun.RunWith.one (fun u => sub59 base _ u rfl) ⟨rfl,Or.inl rfl⟩)
  exact ProcessorRun.RunWith.one (fun u => mov62 base _ u rfl) ⟨rfl,Or.inl rfl⟩

private theorem prefix_cf (base : W) (s : State) :
    (prepared base s).reg 16 = 0 ↔ ¬ (s.reg 5).toNat < (count s).toNat := by
  have small (x : W) : x.toNat % 2^64 = x.toNat := Nat.mod_eq_of_lt x.isLt
  simp [prepared, compareState, move, setAll, Op.eval, count, position,
    small, W.ofBool, BitVec.add_assoc]

private def output (base : W) (s : State) : State :=
  let t := prepared base s
  if t.reg 16 = 0 then localAddress base {t with rip := base+56}
  else imported base {t with rip := base+38}

private theorem executed (base : W) (s : State) (pc : s.rip = base) :
    ProcessorRun.RunWith (Footprint s) (env base) s (output base s) := by
  apply (prefix_run (· ∈ addresses s) base s pc (by simp [addresses])
    (by simp [addresses]) (by simp [addresses]) (by simp [addresses])).trans
  apply ProcessorRun.RunWith.trans
    (ProcessorRun.RunWith.one (fun u => jae36 base _ u rfl) ⟨rfl,Or.inl rfl⟩)
  dsimp only [output]
  split
  next h => simpa only [h, ite_true] using local_run (· ∈ addresses s) base {prepared base s with rip := base+56} rfl
  next h =>
    have owner : ((prepared base s).reg 5 <<< 1)*8+(prepared base s).reg 1 ∈ addresses s := by
      simp [prepared,compareState,move,setAll,addresses,table,position,BitVec.add_assoc]
    have localId : ((prepared base s).reg 5 <<< 1)*8+(prepared base s).reg 1+8 ∈ addresses s := by
      simp [prepared,compareState,move,setAll,addresses,table,position,BitVec.add_assoc]
    simpa only [h, ite_false] using imported_run (· ∈ addresses s) base {prepared base s with rip := base+38} rfl owner localId

private theorem output_answer (base : W) (s : State) :
    ((output base s).reg 7, (output base s).reg 1) = answer s := by
  dsimp only [output]
  split
  next h =>
    have outside := (prefix_cf base s).mp h
    rw [answer, ite_eq_right outside]
    simp [localAddress, prepared, compareState, move, setAll,
      count, position, BitVec.add_assoc]
  next h =>
    have inside : (s.reg 5).toNat < (count s).toNat := by
      have := mt (prefix_cf base s).mpr h
      omega
    rw [answer, ite_eq_left inside]
    simp [imported, prepared, compareState, move, shifted, setAll,
      table, position, BitVec.add_assoc]

private theorem output_frame (base : W) (s : State) (l : Loc)
    (outside : l ∉ [0,1,2,6,7,11,16,17,18,19]) :
    (output base s).reg l = s.reg l := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
  rcases outside with ⟨h0,h1,h2,h6,h7,h11,h16,h17,h18,h19⟩
  dsimp only [output]
  split <;> simp [localAddress, imported, prepared, compareState, move, shifted, setAll,
    h0,h1,h2,h6,h7,h11,h16,h17,h18,h19]

theorem traced (base : W) (s : State) (u : Nat → Loc → W)
    (loaded : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out, es) ∧
      out.rip = base+65 ∧ out.mem = s.mem ∧
      (out.reg 7, out.reg 1) = answer s ∧
      (∀ l, l ∉ [0,1,2,6,7,11,16,17,18,19] → out.reg l = s.reg l) ∧
      ∀ e ∈ es, Footprint s e ∧ (ProcessorRun.image bs).Runs base e := by
  obtain ⟨n, es, ran, readonly⟩ := executed base s pc u
  refine ⟨n, output base s, es, ProcessorRun.run_loaded bs base Observer.standard n u s _ es loaded ran ?_,
    ?_, ?_, output_answer base s, output_frame base s, fun e he => ⟨readonly e he,ProcessorRun.run_inside bs base Observer.standard n u s _ es ran e he⟩⟩
  · intro e he stored
    have := (readonly e he).1
    simp_all
  · dsimp only [output]
    split <;> rfl
  · dsimp only [output]
    split <;> rfl

theorem result (base : W) (s : State) (u : Nat → Loc → W)
    (loaded : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out, es) ∧
      out.rip = base+65 ∧ out.mem = s.mem ∧
      (out.reg 7, out.reg 1) = answer s ∧
      (∀ l, l ∉ [0,1,2,6,7,11,16,17,18,19] → out.reg l = s.reg l) ∧
      ∀ e ∈ es, e.isStore = false := by
  obtain ⟨n,out,es,ran,rip,mem,value,frame,safe⟩ := traced base s u loaded pc
  exact ⟨n,out,es,ran,rip,mem,value,frame,fun e he => (safe e he).1.1⟩

-- The imported function table consists of pairs of 64-bit owner/local indices.
-- Layout states what the loaded bytes represent; it does not assert permissions.
structure Layout (s : State) (xs : List (W × W)) : Prop where
  length : xs.length < 2^64
  size : count s = BitVec.ofNat 64 xs.length
  slots : ∀ i p, xs[i]? = some p →
    s.mem.word (table s + BitVec.ofNat 64 (16*i)) 8 0 = p.1 ∧
    s.mem.word (table s + BitVec.ofNat 64 (16*i) + 8) 8 0 = p.2

private theorem specification (s : State) (xs : List (W × W)) (data : Layout s xs) :
    ((answer s).1.toNat, (answer s).2.toNat) =
      RuntimeResolution.func_addr (s.reg 13).toNat
        (xs.map fun p => (p.1.toNat,p.2.toNat)) (s.reg 5).toNat := by
  have size : (count s).toNat = xs.length := by
    rw [data.size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt data.length]
  cases found : xs[(s.reg 5).toNat]? with
  | none =>
    have outside := List.getElem?_eq_none_iff.mp found
    have sub : (s.reg 5-count s).toNat = (s.reg 5).toNat-xs.length := by
      simp only [BitVec.toNat_sub, size]
      have := (s.reg 5).isLt
      omega
    simp [answer, size, Nat.not_lt.mpr outside, sub, RuntimeResolution.func_addr,
      RuntimeResolution.at_index, RuntimeResolution.ltb]
  | some p =>
    have inside := (List.getElem?_eq_some_iff.mp found).choose
    have slot : (s.reg 5 <<< 1)*8+table s = table s+BitVec.ofNat 64 (16*(s.reg 5).toNat) := by
      rw [← BitVec.mul_twoPow_eq_shiftLeft]
      change (s.reg 5*2)*8+table s = _
      rw [BitVec.mul_assoc, BitVec.ofNat_mul]
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [BitVec.mul_comm, BitVec.add_comm]
      rfl
    obtain ⟨owner,localId⟩ := data.slots _ _ found
    simp only [answer, size, inside, ite_true]
    rw [slot, owner, localId]
    simp only [RuntimeResolution.func_addr, RuntimeResolution.at_index, RuntimeResolution.ltb,
      List.length_map, inside, decide_true, Bool.cond_true, List.getElem?_map, found, Option.map_some]

theorem traced_resolves (base : W) (s : State) (xs : List (W × W)) (u : Nat → Loc → W)
    (loaded : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base) (data : Layout s xs) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out, es) ∧
      out.rip = base+65 ∧ out.mem = s.mem ∧
      ((out.reg 7).toNat, (out.reg 1).toNat) =
        RuntimeResolution.func_addr (s.reg 13).toNat
          (xs.map fun p => (p.1.toNat,p.2.toNat)) (s.reg 5).toNat ∧
      (∀ l, l ∉ [0,1,2,6,7,11,16,17,18,19] → out.reg l = s.reg l) ∧
      ∀ e ∈ es, Footprint s e ∧ (ProcessorRun.image bs).Runs base e := by
  obtain ⟨n,out,es,ran,rip,mem,value,frame,readonly⟩ := traced base s u loaded pc
  refine ⟨n,out,es,ran,rip,mem,?_,frame,readonly⟩
  have h := congrArg (fun p : W × W => (p.1.toNat,p.2.toNat)) value
  exact h.trans (specification s xs data)

theorem resolves (base : W) (s : State) (xs : List (W × W)) (u : Nat → Loc → W)
    (loaded : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base) (data : Layout s xs) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out, es) ∧
      out.rip = base+65 ∧ out.mem = s.mem ∧
      ((out.reg 7).toNat, (out.reg 1).toNat) =
        RuntimeResolution.func_addr (s.reg 13).toNat
          (xs.map fun p => (p.1.toNat,p.2.toNat)) (s.reg 5).toNat ∧
      (∀ l, l ∉ [0,1,2,6,7,11,16,17,18,19] → out.reg l = s.reg l) ∧
      ∀ e ∈ es, e.isStore = false := by
  obtain ⟨n,out,es,ran,rip,mem,value,frame,safe⟩ := traced_resolves base s xs u loaded pc data
  exact ⟨n,out,es,ran,rip,mem,value,frame,fun e he => (safe e he).1.1⟩

#print axioms traced
#print axioms traced_resolves
#print axioms result
#print axioms resolves
end ProcessorResolution
