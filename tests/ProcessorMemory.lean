-- SPDX-License-Identifier: Apache-2.0
-- Connect the existing natural-address byte model to the processor's 64-bit addresses.
import Relocate
import ProcessorRun

open Isa Isa.Core
namespace ProcessorMemory

def memory (m : Relocate.Memory) : Mem := fun a => m a.toNat
def view (m : Mem) : Relocate.Memory := fun a => m (BitVec.ofNat 64 a)

theorem memory_view (m : Mem) : memory (view m) = m := by
  funext a
  simp [memory, view]

theorem read (m : Relocate.Memory) (p n : Nat) (room : p + n ≤ 2^64) :
    (memory m).readNat (BitVec.ofNat 64 p) n = Relocate.little m p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have bound : p < 2^64 := by omega
    have next : BitVec.ofNat 64 p + 1 = BitVec.ofNat 64 (p+1) := by
      rw [BitVec.ofNat_add]; rfl
    rw [Mem.readNat, Relocate.little, next, ih (p+1) (by omega)]
    simp [memory, Nat.mod_eq_of_lt bound]

theorem word (m : Relocate.Memory) (p : Nat) (room : p + 8 ≤ 2^64) :
    (memory m).word (BitVec.ofNat 64 p) 8 0 = BitVec.ofNat 64 (Relocate.word m p) := by
  simpa [Mem.word, Relocate.word] using congrArg (BitVec.ofNat 64) (read m p 8 room)

-- A nonwrapping natural interval describes exactly the modular write footprint.
theorem interval (a : W) (p size : Nat) (room : p + size ≤ 2^64) (positive : 0 < size) :
    (a - BitVec.ofNat 64 p).toNat < size ↔ p ≤ a.toNat ∧ a.toNat < p + size := by
  have pbound : p < 2^64 := by omega
  have abound := a.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt pbound]
  omega

theorem write (m : Relocate.Memory) (p x : Nat) (room : p + 8 ≤ 2^64) (fits : x < 2^64) :
    (memory m).write (BitVec.ofNat 64 p) 8 [BitVec.ofNat 64 x] =
      memory (Relocate.store m p x) := by
  funext a
  have pbound : p < 2^64 := by omega
  have abound := a.isLt
  simp only [Mem.write, memory, Relocate.store, interval a p 8 room (by decide)]
  split
  next inside =>
    have diff : (a - BitVec.ofNat 64 p).toNat = a.toNat - p := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt pbound]
      omega
    have small : a.toNat - p < 8 := by omega
    simp [byteOf, diff, Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small,
      Nat.mod_eq_of_lt fits, Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  next outside => rfl

-- A store entirely after the code image cannot change a subsequently fetched byte.
theorem misses (bs : List Byte) (pc lo hi : Nat) (e : Event)
    (separate : pc + bs.length ≤ lo) (fits : hi ≤ 2^64)
    (within : e.isStore = true → lo ≤ e.addr.toNat ∧ e.addr.toNat + e.size ≤ hi) :
    Isa.Link.Misses (ProcessorRun.image bs) (BitVec.ofNat 64 pc) e := by
  intro stored k hk
  obtain ⟨lower, upper⟩ := within stored
  change k < bs.length at hk
  have codeBound : pc + k < 2^64 := by omega
  rw [← BitVec.ofNat_add]
  by_cases positive : 0 < e.size
  · have room : e.addr.toNat + e.size ≤ 2^64 := by omega
    have no : ¬ (e.addr.toNat ≤ pc+k ∧ pc+k < e.addr.toNat + e.size) := by omega
    have range := interval (BitVec.ofNat 64 (pc+k)) e.addr.toNat e.size room positive
    simpa [Nat.mod_eq_of_lt codeBound] using mt range.mp (by simpa [Nat.mod_eq_of_lt codeBound] using no)
  · have zero : e.size = 0 := by omega
    simp [zero]

end ProcessorMemory
