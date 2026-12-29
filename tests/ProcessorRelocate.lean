-- SPDX-License-Identifier: Apache-2.0
-- Fetched-byte execution of the startup relocation loop.
import Processor
import ProcessorMemory
open Isa Isa.Core Isa.X86
open ProcessorRun (move compareState RunWith)
namespace ProcessorRelocate
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option Elab.async false

abbrev entry := Relocate.entry
abbrev first := Relocate.first
abbrev stop := Relocate.stop
def bs : List Byte := relocation.map (BitVec.ofNat 8)
def codeBase (load : W) : W := load + BitVec.ofNat 64 entry
def env (load : W) : Env := (ProcessorRun.codeEnv bs (codeBase load)).seenBy Observer.standard

private theorem decoded_at (load : W) (offset len : Nat) (i : Instr)
    (small : offset < 2^64) (dec : decode (bs.drop offset) = some (i, len)) :
    (env load).code (codeBase load + BitVec.ofNat 64 offset) =
      some (i.seenBy Observer.standard, codeBase load + BitVec.ofNat 64 (offset + len)) :=
  ProcessorRun.code_at bs (codeBase load) Observer.standard offset len i small dec

def addState (s : State) (nx : W) (dst : Loc) (a b : W) : State :=
  { s with
    reg := setAll s.reg [(dst,a+b),(16,Op.eval (.carry 64) a b 0),
      (19,Op.eval (.ovfAdd 64) a b 0),(17,W.ofBool (a+b = 0)),(18,W.ext (a+b) 63 1)]
    rip := nx }

private theorem lea0 (load : W) (s : State) (u : Loc → W) (pc : s.rip = codeBase load + 0) :
    step (env load) u s = some (move s (codeBase load + 7) 3 (load), ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at load 0 7 {mn := .s .lea, ops := [.r 3 64, .mem {rel := true, disp := (-280447)}]} (by decide) (by decide +kernel)
  change (env load).code (codeBase load + 0) = some ({mn := .s .lea, ops := [.r 3 64, .mem {rel := true, disp := (-280447)}]}, codeBase load + 7) at h
  rw [step, pc, h]
  rw [← pc]
  change (some (move s (codeBase load + 7) 3 (codeBase load + 7 + (-280447)), ⟨s.rip, 0, 0, false, []⟩) : Option (State × Event)) = _
  simp [codeBase, entry, Relocate.entry, BitVec.add_assoc]

private theorem lea7 (load : W) (s : State) (u : Loc → W) (pc : s.rip = codeBase load + 7) :
    step (env load) u s = some (move s (codeBase load + 14) 6 (load + 0x1000), ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at load 7 7 {mn := .s .lea, ops := [.r 6 64, .mem {rel := true, disp := (-276358)}]} (by decide) (by decide +kernel)
  change (env load).code (codeBase load + 7) = some ({mn := .s .lea, ops := [.r 6 64, .mem {rel := true, disp := (-276358)}]}, codeBase load + 14) at h
  rw [step, pc, h]
  rw [← pc]
  change (some (move s (codeBase load + 14) 6 (codeBase load + 14 + (-276358)), ⟨s.rip, 0, 0, false, []⟩) : Option (State × Event)) = _
  simp [codeBase, entry, Relocate.entry, BitVec.add_assoc]

private theorem lea14 (load : W) (s : State) (u : Loc → W) (pc : s.rip = codeBase load + 14) :
    step (env load) u s = some (move s (codeBase load + 21) 7 (load + 0x2590), ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at load 14 7 {mn := .s .lea, ops := [.r 7 64, .mem {rel := true, disp := (-270845)}]} (by decide) (by decide +kernel)
  change (env load).code (codeBase load + 14) = some ({mn := .s .lea, ops := [.r 7 64, .mem {rel := true, disp := (-270845)}]}, codeBase load + 21) at h
  rw [step, pc, h]
  rw [← pc]
  change (some (move s (codeBase load + 21) 7 (codeBase load + 21 + (-270845)), ⟨s.rip, 0, 0, false, []⟩) : Option (State × Event)) = _
  simp [codeBase, entry, Relocate.entry, BitVec.add_assoc]

private theorem cmp21 (load : W) (s : State) (u : Loc → W) (pc : s.rip = codeBase load + 21) :
    step (env load) u s = some (compareState s (codeBase load + 24) 64 (s.reg 6) (s.reg 7), ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at load 21 3 {mn := .s .cmp, ops := [.r 6 64, .r 7 64]} (by decide) (by decide +kernel)
  change (env load).code (codeBase load + 21) = some ({mn := .s .cmp, ops := [.r 6 64, .r 7 64]}, codeBase load + 24) at h
  rw [step, pc, h]
  rw [← pc]
  have trunc (x : W) : W.ext x 0 64 = x := by
    simp only [W.ext, Nat.shiftRight_zero, Nat.mod_eq_of_lt x.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change (some (⟨setAll s.reg [(16, Op.eval (.borrow 64) (s.reg 6) (s.reg 7) 0),
    (19, Op.eval (.ovfSub 64) (s.reg 6) (s.reg 7) 0),
    (17, W.ofBool (s.reg 6 - s.reg 7 = 0)), (18, W.ext (s.reg 6 - s.reg 7) 63 1)], s.mem, _⟩,
    ⟨s.rip, 0, 0, false, []⟩) : Option (State × Event)) = _
  simp only [compareState, trunc]

private theorem je24 (load : W) (s : State) (u : Loc → W) (pc : s.rip = codeBase load + 24) :
    step (env load) u s = some ({s with rip := if s.reg 17 = 0 then codeBase load + 30 else codeBase load + 55}, ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at load 24 6 {mn := .s (.jcc .e), ops := [.rel 25]} (by decide) (by decide +kernel)
  change (env load).code (codeBase load + 24) = some ({mn := .s (.jcc .e), ops := [.rel 25]}, codeBase load + 30) at h
  rw [step, pc, h]
  rw [← pc]
  change (some (⟨s.reg, s.mem, if s.reg 17 = 0 then codeBase load + 30 else codeBase load + 30 + 25⟩, ⟨s.rip, 0, 0, false, []⟩) : Option (State × Event)) = _
  by_cases z : s.reg 17 = 0#64 <;> simp [z, BitVec.add_assoc]

private theorem load30 (load : W) (s : State) (u : Loc → W) (pc : s.rip = codeBase load + 30) :
    step (env load) u s = some (move s (codeBase load + 33) 0 (s.mem.word (s.reg 6 + 0) 8 0), ⟨s.rip, (s.reg 6 + 0), 8, false, [s.mem.word (s.reg 6 + 0) 8 0]⟩) := by
  have h := decoded_at load 30 3 {mn := .s .mov, ops := [.r 0 64, .mem {base := some 6, disp := 0, size := 8}]} (by decide) (by decide +kernel)
  change (env load).code (codeBase load + 30) = some ({mn := .s .mov, ops := [.r 0 64, .mem {base := some 6, disp := 0, size := 8}]}, codeBase load + 33) at h
  rw [step, pc, h]
  rw [← pc]
  change (if ((s.reg 6 + 0).toNat % 1 == 0) && true then
    some (move s (codeBase load + 33) 0 (s.mem.word (s.reg 6 + 0) 8 0), ⟨s.rip, (s.reg 6 + 0), 8, false, [s.mem.word (s.reg 6 + 0) 8 0]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem load33 (load : W) (s : State) (u : Loc → W) (pc : s.rip = codeBase load + 33) :
    step (env load) u s = some (move s (codeBase load + 37) 1 (s.mem.word (s.reg 6 + 16) 8 0), ⟨s.rip, (s.reg 6 + 16), 8, false, [s.mem.word (s.reg 6 + 16) 8 0]⟩) := by
  have h := decoded_at load 33 4 {mn := .s .mov, ops := [.r 1 64, .mem {base := some 6, disp := 16, size := 8}]} (by decide) (by decide +kernel)
  change (env load).code (codeBase load + 33) = some ({mn := .s .mov, ops := [.r 1 64, .mem {base := some 6, disp := 16, size := 8}]}, codeBase load + 37) at h
  rw [step, pc, h]
  rw [← pc]
  change (if ((s.reg 6 + 16).toNat % 1 == 0) && true then
    some (move s (codeBase load + 37) 1 (s.mem.word (s.reg 6 + 16) 8 0), ⟨s.rip, (s.reg 6 + 16), 8, false, [s.mem.word (s.reg 6 + 16) 8 0]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem add37 (load : W) (s : State) (u : Loc → W) (pc : s.rip = codeBase load + 37) :
    step (env load) u s = some (addState s (codeBase load + 40) 0 (s.reg 0) (s.reg 3), ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at load 37 3 {mn := .s .add, ops := [.r 0 64, .r 3 64]} (by decide) (by decide +kernel)
  change (env load).code (codeBase load + 37) = some ({mn := .s .add, ops := [.r 0 64, .r 3 64]}, codeBase load + 40) at h
  rw [step, pc, h]
  rw [← pc]
  rfl

private theorem add40 (load : W) (s : State) (u : Loc → W) (pc : s.rip = codeBase load + 40) :
    step (env load) u s = some (addState s (codeBase load + 43) 1 (s.reg 1) (s.reg 3), ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at load 40 3 {mn := .s .add, ops := [.r 1 64, .r 3 64]} (by decide) (by decide +kernel)
  change (env load).code (codeBase load + 40) = some ({mn := .s .add, ops := [.r 1 64, .r 3 64]}, codeBase load + 43) at h
  rw [step, pc, h]
  rw [← pc]
  rfl

private theorem store43 (load : W) (s : State) (u : Loc → W) (pc : s.rip = codeBase load + 43) :
    step (env load) u s = some ({s with mem := s.mem.write (s.reg 0) 8 [s.reg 1], rip := codeBase load + 46}, ⟨s.rip, s.reg 0, 8, true, []⟩) := by
  have h := decoded_at load 43 3 {mn := .s .mov, ops := [.mem {base := some 0, size := 8}, .r 1 64]} (by decide) (by decide +kernel)
  change (env load).code (codeBase load + 43) = some ({mn := .s .mov, ops := [.mem {base := some 0, size := 8}, .r 1 64]}, codeBase load + 46) at h
  rw [step, pc, h]
  rw [← pc]
  change (if ((s.reg 0 + 0).toNat % 1 == 0) && true then
    some (⟨s.reg, s.mem.write (s.reg 0 + 0) 8 [s.reg 1], codeBase load + 46⟩,
      ⟨s.rip, s.reg 0 + 0, 8, true, []⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem add46 (load : W) (s : State) (u : Loc → W) (pc : s.rip = codeBase load + 46) :
    step (env load) u s = some (addState s (codeBase load + 50) 6 (s.reg 6) 24, ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at load 46 4 {mn := .s .add, ops := [.r 6 64, .imm 24]} (by decide) (by decide +kernel)
  change (env load).code (codeBase load + 46) = some ({mn := .s .add, ops := [.r 6 64, .imm 24]}, codeBase load + 50) at h
  rw [step, pc, h]
  rw [← pc]
  rfl

private theorem jmp50 (load : W) (s : State) (u : Loc → W) (pc : s.rip = codeBase load + 50) :
    step (env load) u s = some ({s with rip := codeBase load + 21}, ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at load 50 5 {mn := .s .jmp, ops := [.rel (-34)]} (by decide) (by decide +kernel)
  change (env load).code (codeBase load + 50) = some ({mn := .s .jmp, ops := [.rel (-34)]}, codeBase load + 55) at h
  rw [step, pc, h]
  rw [← pc]
  change (some (⟨s.reg, s.mem, codeBase load + 55 + (-34)⟩, ⟨s.rip, 0, 0, false, []⟩) : Option (State × Event)) = _
  simp only [BitVec.add_assoc]
  rfl

-- Every store stays in the writable segment; non-store events impose no condition.
def Within (lo hi : Nat) (e : Event) : Prop :=
  e.isStore = true → lo ≤ e.addr.toNat ∧ e.addr.toNat + e.size ≤ hi

-- Preserve the store frame and bound every nonempty read to the relocation table.
def Accesses (load : W) (lo hi : Nat) (e : Event) : Prop :=
  Within lo hi e ∧ (e.isStore = false → e.size = 0 ∨
    (load.toNat + first ≤ e.addr.toNat ∧ e.addr.toNat + e.size ≤ load.toNat + stop))

def Frame (s out : State) : Prop :=
  ∀ l, l ∈ [2,4,5,8,9,10,11,12,13,14,15] → out.reg l = s.reg l

private theorem Frame.trans {s mid out : State} (a : Frame s mid) (b : Frame mid out) :
    Frame s out := fun l h => (b l h).trans (a l h)

private theorem start (load : W) (s : State) (lo hi : Nat) (pc : s.rip = codeBase load) :
    ∃ out, RunWith (Accesses load lo hi) (env load) s out ∧ out.mem = s.mem ∧
      out.reg 3 = load ∧ out.reg 6 = load + 0x1000 ∧ out.reg 7 = load + 0x2590 ∧
      Frame s out ∧ out.rip = codeBase load + 21 := by
  let s1 := move s (codeBase load + 7) 3 load
  let s2 := move s1 (codeBase load + 14) 6 (load + 0x1000)
  let out := move s2 (codeBase load + 21) 7 (load + 0x2590)
  have a : RunWith (Accesses load lo hi) (env load) s s1 :=
    .one (fun u => lea0 load s u (by simpa using pc)) (by simp [Accesses, Within])
  have b : RunWith (Accesses load lo hi) (env load) s1 s2 :=
    .one (fun u => lea7 load s1 u rfl) (by simp [Accesses, Within])
  have c : RunWith (Accesses load lo hi) (env load) s2 out :=
    .one (fun u => lea14 load s2 u rfl) (by simp [Accesses, Within])
  exact ⟨out, a.trans (b.trans c), by simp [Frame, out, s2, s1, move]⟩

private theorem check (load : W) (s : State) (lo hi : Nat) (pc : s.rip = codeBase load + 21) :
    ∃ out, RunWith (Accesses load lo hi) (env load) s out ∧ out.mem = s.mem ∧
      (∀ l, l < 16 → out.reg l = s.reg l) ∧
      out.rip = if s.reg 6 = s.reg 7 then codeBase load + 55 else codeBase load + 30 := by
  let mid := compareState s (codeBase load + 24) 64 (s.reg 6) (s.reg 7)
  let out : State := {mid with rip := if mid.reg 17 = 0 then codeBase load + 30 else codeBase load + 55}
  have a : RunWith (Accesses load lo hi) (env load) s mid :=
    .one (fun u => cmp21 load s u pc) (by simp [Accesses, Within])
  have b : RunWith (Accesses load lo hi) (env load) mid out :=
    .one (fun u => je24 load mid u rfl) (by simp [Accesses, Within])
  refine ⟨out, a.trans b, rfl, ?_, ?_⟩
  · intro l hl
    have h16 : l ≠ 16 := Nat.ne_of_lt (Nat.lt_of_lt_of_le hl (by decide))
    have h17 : l ≠ 17 := Nat.ne_of_lt (Nat.lt_of_lt_of_le hl (by decide))
    have h18 : l ≠ 18 := Nat.ne_of_lt (Nat.lt_of_lt_of_le hl (by decide))
    have h19 : l ≠ 19 := Nat.ne_of_lt (Nat.lt_of_lt_of_le hl (by decide))
    simp [out, mid, compareState, setAll, h16, h17, h18, h19]
  · have trunc (x : W) : W.ext x 0 64 = x := by
      simp [W.ext, Nat.mod_eq_of_lt x.isLt]
    have eq : s.reg 6 - s.reg 7 = 0#64 ↔ s.reg 6 = s.reg 7 := by
      rw [BitVec.sub_eq_iff_eq_add, BitVec.zero_add]
    by_cases same : s.reg 6 = s.reg 7 <;>
      simp [out, mid, compareState, setAll, trunc, eq, W.ofBool, same]

private theorem body (load : W) (s : State) (lo hi : Nat)
    (pc : s.rip = codeBase load + 30)
    (reads : load.toNat + first ≤ (s.reg 6).toNat ∧
      (s.reg 6).toNat + 24 ≤ load.toNat + stop)
    (room : load.toNat + stop < 2^64)
    (dest : lo ≤ (s.mem.word (s.reg 6) 8 0 + s.reg 3).toNat ∧
      (s.mem.word (s.reg 6) 8 0 + s.reg 3).toNat + 8 ≤ hi) :
    ∃ out, RunWith (Accesses load lo hi) (env load) s out ∧
      out.mem = s.mem.write (s.mem.word (s.reg 6) 8 0 + s.reg 3) 8
        [s.mem.word (s.reg 6 + 16) 8 0 + s.reg 3] ∧
      out.reg 6 = s.reg 6 + 24 ∧ out.reg 3 = s.reg 3 ∧ out.reg 7 = s.reg 7 ∧
      Frame s out ∧ out.rip = codeBase load + 21 := by
  let s1 := move s (codeBase load + 33) 0 (s.mem.word (s.reg 6 + 0) 8 0)
  let s2 := move s1 (codeBase load + 37) 1 (s1.mem.word (s1.reg 6 + 16) 8 0)
  let s3 := addState s2 (codeBase load + 40) 0 (s2.reg 0) (s2.reg 3)
  let s4 := addState s3 (codeBase load + 43) 1 (s3.reg 1) (s3.reg 3)
  let s5 : State := {s4 with mem := s4.mem.write (s4.reg 0) 8 [s4.reg 1], rip := codeBase load + 46}
  let s6 := addState s5 (codeBase load + 50) 6 (s5.reg 6) 24
  let out : State := {s6 with rip := codeBase load + 21}
  have a : RunWith (Accesses load lo hi) (env load) s s1 :=
    .one (fun u => load30 load s u pc) (by
      simp only [Accesses, Within]
      refine ⟨by simp, fun _ => Or.inr ?_⟩
      change load.toNat + first ≤ (s.reg 6 + 0).toNat ∧
        (s.reg 6 + 0).toNat + 8 ≤ load.toNat + stop
      simpa using And.intro reads.1 (show (s.reg 6).toNat + 8 ≤ load.toNat + stop by omega))
  have b : RunWith (Accesses load lo hi) (env load) s1 s2 :=
    .one (fun u => load33 load s1 u rfl) (by
      simp only [Accesses, Within]
      refine ⟨by simp, fun _ => Or.inr ?_⟩
      change load.toNat + first ≤ (s.reg 6 + 16).toNat ∧
        (s.reg 6 + 16).toNat + 8 ≤ load.toNat + stop
      rw [BitVec.toNat_add]
      change load.toNat + first ≤ ((s.reg 6).toNat + 16) % 2^64 ∧
        ((s.reg 6).toNat + 16) % 2^64 + 8 ≤ load.toNat + stop
      omega)
  have c : RunWith (Accesses load lo hi) (env load) s2 s3 :=
    .one (fun u => add37 load s2 u rfl) (by simp [Accesses, Within])
  have d : RunWith (Accesses load lo hi) (env load) s3 s4 :=
    .one (fun u => add40 load s3 u rfl) (by simp [Accesses, Within])
  have e : RunWith (Accesses load lo hi) (env load) s4 s5 :=
    .one (fun u => store43 load s4 u rfl)
      (by simpa [Accesses, Within, s4, s3, s2, s1, addState, move, setAll] using dest)
  have f : RunWith (Accesses load lo hi) (env load) s5 s6 :=
    .one (fun u => add46 load s5 u rfl) (by simp [Accesses, Within])
  have g : RunWith (Accesses load lo hi) (env load) s6 out :=
    .one (fun u => jmp50 load s6 u rfl) (by simp [Accesses, Within])
  exact ⟨out, a.trans (b.trans (c.trans (d.trans (e.trans (f.trans g))))),
    by simp [Frame, out, s6, s5, s4, s3, s2, s1, addState, move, setAll]⟩


private theorem scan (base pos lo hi : Nat) (s : State) (original m : Relocate.Memory)
    (rows : List (Nat × Nat))
    (valid : Relocate.table original lo hi pos rows)
    (count : pos + 24 * rows.length = base + stop)
    (started : base + first ≤ pos)
    (separate : stop < lo) (_ordered : lo ≤ hi) (fits : base + hi ≤ 2^64)
    (same : Relocate.unchanged m original base lo hi)
    (mem : s.mem = ProcessorMemory.memory m)
    (pc : s.rip = codeBase (BitVec.ofNat 64 base) + 21)
    (bias : s.reg 3 = BitVec.ofNat 64 base)
    (ptr : s.reg 6 = BitVec.ofNat 64 pos)
    (limit : s.reg 7 = BitVec.ofNat 64 (base + stop)) :
    ∃ out, RunWith (Accesses (BitVec.ofNat 64 base) (base+lo) (base+hi)) (env (BitVec.ofNat 64 base)) s out ∧
      out.mem = ProcessorMemory.memory (Relocate.applyRows base m rows) ∧
      Relocate.unchanged (Relocate.applyRows base m rows) original base lo hi ∧
      Frame s out ∧ out.reg 3 = BitVec.ofNat 64 base ∧
      out.reg 6 = BitVec.ofNat 64 (base + stop) ∧ out.reg 7 = BitVec.ofNat 64 (base + stop) ∧
      out.rip = codeBase (BitVec.ofNat 64 base) + 55 := by
  have baseWord : (BitVec.ofNat 64 base).toNat = base := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  induction rows generalizing pos s m with
  | nil =>
    have done : pos = base + stop := by simpa using count
    obtain ⟨out, run, memOut, regs, pcOut⟩ := check (BitVec.ofNat 64 base) s (base+lo) (base+hi) pc
    have equal : s.reg 6 = s.reg 7 := by rw [ptr, limit, done]
    refine ⟨out, run, memOut.trans mem, same, ?_, ?_, ?_, ?_, ?_⟩
    · intro l hl
      exact regs l (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    · exact (regs 3 (by decide)).trans bias
    · exact (regs 6 (by decide)).trans (ptr.trans (congrArg (BitVec.ofNat 64) done))
    · exact (regs 7 (by decide)).trans limit
    · simpa [equal] using pcOut
  | cons row rest ih =>
    obtain ⟨dest, addend⟩ := row
    obtain ⟨dst, _, src, below, above, address, tail⟩ := valid
    simp only [List.length_cons] at count
    have posBound : pos < base + stop := by omega
    have endBound : base + stop < 2^64 := by omega
    have ptrBound : pos < 2^64 := by omega
    have nextBound : pos+24 < 2^64 := by omega
    have destBound : base+dest+8 ≤ 2^64 := by omega
    have valueBound : base+addend < 2^64 := by omega
    have before : ∀ i, i < base+lo → m i = original i := fun i h => same i (.inl h)
    have d : Relocate.word m pos = dest :=
      (Relocate.wordBefore before pos (by omega)).trans dst
    have a : Relocate.word m (pos+16) = addend :=
      (Relocate.wordBefore before (pos+16) (by omega)).trans src
    obtain ⟨mid, testRun, midMem, regs, midPc⟩ := check (BitVec.ofNat 64 base) s (base+lo) (base+hi) pc
    have different : s.reg 6 ≠ s.reg 7 := by
      rw [ptr, limit]
      intro eq
      have := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ptrBound, Nat.mod_eq_of_lt endBound] at this
      omega
    have bodyPc : mid.rip = codeBase (BitVec.ofNat 64 base) + 30 := by simpa [different] using midPc
    have midPtr : mid.reg 6 = BitVec.ofNat 64 pos := (regs 6 (by decide)).trans ptr
    have midBias : mid.reg 3 = BitVec.ofNat 64 base := (regs 3 (by decide)).trans bias
    have destWord : mid.mem.word (mid.reg 6) 8 0 = BitVec.ofNat 64 dest := by
      rw [midMem, mem, midPtr, ProcessorMemory.word m pos (by omega), d]
    have addendWord : mid.mem.word (mid.reg 6+16) 8 0 = BitVec.ofNat 64 addend := by
      rw [midMem, mem, midPtr, show BitVec.ofNat 64 pos + 16 = BitVec.ofNat 64 (pos+16) by
        rw [BitVec.ofNat_add]; rfl]
      rw [ProcessorMemory.word m (pos+16) (by omega), a]
    have destSum : mid.mem.word (mid.reg 6) 8 0 + mid.reg 3 = BitVec.ofNat 64 (base+dest) := by
      rw [destWord, midBias, ← BitVec.ofNat_add, Nat.add_comm dest]
    have addendSum : mid.mem.word (mid.reg 6+16) 8 0 + mid.reg 3 = BitVec.ofNat 64 (base+addend) := by
      rw [addendWord, midBias, ← BitVec.ofNat_add, Nat.add_comm addend]
    obtain ⟨next, bodyRun, written, advance, biasKept, limitKept, frame, nextPc⟩ :=
      body (BitVec.ofNat 64 base) mid (base+lo) (base+hi) bodyPc (by
        rw [baseWord, midPtr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ptrBound]
        exact ⟨started, by omega⟩) (by rw [baseWord]; omega) (by
        rw [destSum, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show base+dest < 2^64 by omega)]
        exact ⟨by omega, by omega⟩)
    let nextMem := Relocate.store m (base+dest) (base+addend)
    have newMem : next.mem = ProcessorMemory.memory nextMem := by
      rw [written, destSum, addendSum, midMem, mem, ProcessorMemory.write m (base+dest) (base+addend) destBound valueBound]
    have kept : Relocate.unchanged nextMem original base lo hi := by
      intro i outside
      change (if base+dest ≤ i ∧ i < base+dest+8 then _ else _) = _
      rw [ite_eq_right (by omega), same i outside]
    have nextPtr : next.reg 6 = BitVec.ofNat 64 (pos+24) := by
      rw [advance, midPtr, BitVec.ofNat_add]; rfl
    have combined : Frame s next := by
      intro l hl
      exact (frame l hl).trans (regs l (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
    obtain ⟨out, restRun, restMem, restSame, restFrame, restBias, restPtr, restLimit, restPc⟩ :=
      ih (pos+24) next nextMem tail (by omega) (by omega) kept newMem nextPc (biasKept.trans midBias)
        nextPtr (limitKept.trans ((regs 7 (by decide)).trans limit))
    exact ⟨out, testRun.trans (bodyRun.trans restRun), restMem, restSame,
      combined.trans restFrame, restBias, restPtr, restLimit, restPc⟩


private theorem misses (base lo hi : Nat) (e : Event)
    (separate : entry + bs.length ≤ lo) (fits : base + hi ≤ 2^64)
    (within : Within (base+lo) (base+hi) e) :
    Isa.Link.Misses (ProcessorRun.image bs) (codeBase (BitVec.ofNat 64 base)) e := by
  have disjoint : (base+entry) + bs.length ≤ base+lo := by omega
  simpa only [codeBase, ← BitVec.ofNat_add] using
    ProcessorMemory.misses bs (base+entry) (base+lo) (base+hi) e disjoint fits within

-- The exact bytes fetched by the independent processor apply the original
-- specification's relocation rows, in order, and leave all other bytes intact.
theorem traced (s : State) (base lo hi : Nat) (rows : List (Nat × Nat))
    (loaded : (ProcessorRun.image bs).In (codeBase (BitVec.ofNat 64 base)) s.mem)
    (pc : s.rip = codeBase (BitVec.ofNat 64 base))
    (valid : Relocate.table (ProcessorMemory.view s.mem) lo hi (base+first) rows)
    (count : first + 24 * rows.length = stop)
    (separate : entry + bs.length ≤ lo) (ordered : lo ≤ hi) (fits : base+hi ≤ 2^64)
    (u : Nat → Loc → W) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out, es) ∧
      out.mem = ProcessorMemory.memory (Relocate.applyRows base (ProcessorMemory.view s.mem) rows) ∧
      (∀ a : W, a.toNat < base+lo ∨ base+hi ≤ a.toNat → out.mem a = s.mem a) ∧
      Frame s out ∧ out.reg 3 = BitVec.ofNat 64 base ∧
      out.reg 6 = BitVec.ofNat 64 (base+stop) ∧ out.reg 7 = BitVec.ofNat 64 (base+stop) ∧
      out.rip = codeBase (BitVec.ofNat 64 base) + 55 ∧
      ∀ e ∈ es, Accesses (BitVec.ofNat 64 base) (base+lo) (base+hi) e ∧
        (ProcessorRun.image bs).Runs (codeBase (BitVec.ofNat 64 base)) e := by
  obtain ⟨mid, startRun, mem, bias, ptr, limit, frame, midPc⟩ :=
    start (BitVec.ofNat 64 base) s (base+lo) (base+hi) pc
  have tableBefore : stop < lo := Nat.lt_of_lt_of_le (by decide : stop < entry + bs.length) separate
  have beginPtr : mid.reg 6 = BitVec.ofNat 64 (base+first) := by
    rw [ptr, BitVec.ofNat_add]; rfl
  have endPtr : mid.reg 7 = BitVec.ofNat 64 (base+stop) := by
    rw [limit, BitVec.ofNat_add]; rfl
  have midMem : mid.mem = ProcessorMemory.memory (ProcessorMemory.view s.mem) := by
    rw [ProcessorMemory.memory_view]; exact mem
  obtain ⟨out, loopRun, written, unchanged, loopFrame, finalBias, finalPtr, finalLimit, finalPc⟩ :=
    scan base (base+first) lo hi mid (ProcessorMemory.view s.mem) (ProcessorMemory.view s.mem)
      rows valid (by omega) (by omega) tableBefore ordered fits (fun _ _ => rfl) midMem midPc bias beginPtr endPtr
  obtain ⟨n, es, execution, stores⟩ := (startRun.trans loopRun) u
  refine ⟨n, out, es, ProcessorRun.run_loaded bs (codeBase (BitVec.ofNat 64 base)) Observer.standard
    n u s out es loaded execution (fun e he => misses base lo hi e separate fits (stores e he).1),
    written, ?_, frame.trans loopFrame, finalBias, finalPtr, finalLimit, finalPc,
    fun e he => ⟨stores e he, ProcessorRun.run_inside bs _ Observer.standard n u s out es execution e he⟩⟩
  intro a outside
  rw [written]
  exact (unchanged a.toNat outside).trans (by simp [ProcessorMemory.view])

theorem result (s : State) (base lo hi : Nat) (rows : List (Nat × Nat))
    (loaded : (ProcessorRun.image bs).In (codeBase (BitVec.ofNat 64 base)) s.mem)
    (pc : s.rip = codeBase (BitVec.ofNat 64 base))
    (valid : Relocate.table (ProcessorMemory.view s.mem) lo hi (base+first) rows)
    (count : first + 24 * rows.length = stop)
    (separate : entry + bs.length ≤ lo) (ordered : lo ≤ hi) (fits : base+hi ≤ 2^64)
    (u : Nat → Loc → W) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out, es) ∧
      out.mem = ProcessorMemory.memory (Relocate.applyRows base (ProcessorMemory.view s.mem) rows) ∧
      (∀ a : W, a.toNat < base+lo ∨ base+hi ≤ a.toNat → out.mem a = s.mem a) ∧
      Frame s out ∧ out.reg 3 = BitVec.ofNat 64 base ∧
      out.reg 6 = BitVec.ofNat 64 (base+stop) ∧ out.reg 7 = BitVec.ofNat 64 (base+stop) ∧
      out.rip = codeBase (BitVec.ofNat 64 base) + 55 ∧
      ∀ e ∈ es, Within (base+lo) (base+hi) e := by
  obtain ⟨n,out,es,ran,mem,same,frame,bias,ptr,limit,exit,safe⟩ :=
    traced s base lo hi rows loaded pc valid count separate ordered fits u
  exact ⟨n,out,es,ran,mem,same,frame,bias,ptr,limit,exit,fun e he => (safe e he).1.1⟩

#print axioms traced
#print axioms result
end ProcessorRelocate
