-- SPDX-License-Identifier: Apache-2.0
import ProcessorLeb128Blocks
open Isa Isa.Core
open ProcessorDecoder (Bytes pointers Apart)
namespace ProcessorLeb128
set_option maxHeartbeats 1000000

def Fits (bound n : Nat) : Option (Nat × Nat) → Prop
  | none => True
  | some (v,k) => v < bound ∧ 0 < k ∧ k ≤ n

theorem fits (bound : Nat) (xs : List Byte) :
    Fits bound xs.length (RuntimeLeb128.unsigned bound (xs.map BitVec.toNat)) := by
  induction xs generalizing bound with
  | nil => trivial
  | cons b xs ih =>
    simp only [RuntimeLeb128.unsigned,RuntimeLeb128.ltb,List.map_cons,List.length_cons,
      Bool.cond_eq_ite,decide_eq_true_eq]
    by_cases small : b.toNat < 128
    · by_cases inside : b.toNat < bound <;> simp [small,inside,Fits]
    simp only [small,↓reduceIte]
    by_cases more : 128 < bound
    · simp only [more,↓reduceIte]
      have child := ih (bound/128)
      cases h : RuntimeLeb128.unsigned (bound/128) (xs.map BitVec.toNat) with
      | none => trivial
      | some p =>
        obtain ⟨v,k⟩ := p
        rw [h] at child
        have byteRange := b.isLt
        change v < bound/128 ∧ 0 < k ∧ k ≤ xs.length at child
        change b.toNat-128+128*v < bound ∧ 0 < k+1 ∧ k+1 ≤ xs.length+1
        omega
    · simp [more,Fits]

-- A result tag of zero is rejection; successful results also return the width.
def Answer (out : State) : Option (Nat × Nat) → Prop
  | none => out.reg 0 = 0
  | some (v,k) => out.reg 0 = 1 ∧ (out.reg 2).toNat = v ∧ (out.reg 1).toNat = k

def Keeps (s out : State) : Prop :=
  ∀ l, l ∉ [0,1,2,3,4,6,7,16,17,18,19] → out.reg l = s.reg l

theorem Keeps.trans {s mid out : State} (h : Keeps s mid) (g : Keeps mid out) : Keeps s out :=
  fun l hl => (g l hl).trans (h l hl)

def low (s : State) (depth : Nat) := (s.reg 4).toNat+8-32*(depth+1)
def Room (s : State) (depth : Nat) : Prop :=
  (s.reg 4).toNat < 2^63 ∧ (s.reg 15).toNat+32*(depth+1) ≤ (s.reg 4).toNat+8

def Separate (s : State) (xs : List Byte) (depth : Nat) :=
  Apart (low s depth) (s.reg 4).toNat (s.reg 7) xs

def Result (s out : State) (xs : List Byte) (depth : Nat) : Prop :=
  Answer out (RuntimeLeb128.unsigned (s.reg 2).toNat (xs.map BitVec.toNat)) ∧
  out.reg 3 = s.reg 3 ∧ out.reg 4 = s.reg 4+8 ∧ out.rip = s.mem.word (s.reg 4) 8 0 ∧
  (∀ l, l ∉ [0,1,2,4,6,7,16,17,18,19] → out.reg l = s.reg l) ∧
  StackMemory.Frame (low s depth) (s.reg 4).toNat s.mem out.mem

def Allowed (s : State) (xs : List Byte) (depth : Nat) (e : Event) : Prop :=
  (e.isStore = false ∧ e.size = 0) ∨
  (e.isStore = false ∧ e.size = 1 ∧ e.addr ∈ pointers (s.reg 7) xs) ∨
  (e.size = 8 ∧ low s depth ≤ e.addr.toNat ∧
    e.addr.toNat+8 ≤ (s.reg 4).toNat+(if e.isStore then 0 else 8))

end ProcessorLeb128
