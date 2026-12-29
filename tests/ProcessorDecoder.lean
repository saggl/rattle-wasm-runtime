-- SPDX-License-Identifier: Apache-2.0
import ProcessorRun
open Isa Isa.Core
open ProcessorRun (move compareState)
namespace StackMemory

-- A finite stack interval is described independently of the values written.
def Frame (lo hi : Nat) (m out : Mem) :=
  ∀ a : W, a.toNat < lo ∨ hi ≤ a.toNat → out a = m a

theorem frame_trans (lo hi : Nat) (a b c : Mem) (ab : Frame lo hi a b) (bc : Frame lo hi b c) :
    Frame lo hi a c := fun p hp => (bc p hp).trans (ab p hp)

theorem frame_word (lo hi : Nat) (m out : Mem) (a : W) (h : Frame lo hi m out)
    (outside : ∀ j < 8, (a+BitVec.ofNat 64 j).toNat < lo ∨ hi ≤ (a+BitVec.ofNat 64 j).toNat) :
    out.word a 8 0 = m.word a 8 0 := by
  apply Isa.Abi.word_congr
  intro j hj _
  simpa only [Nat.mul_zero,Nat.zero_add] using h (a+BitVec.ofNat 64 j) (outside j hj)

theorem frame_write (lo hi : Nat) (m : Mem) (p v : W)
    (lower : lo ≤ p.toNat) (upper : p.toNat+8 ≤ hi) (fits : hi ≤ 2^64) :
    Frame lo hi m (m.write p 8 [v]) := by
  intro a outside
  have ap := a.isLt
  have pp := p.isLt
  have disjoint : ¬ (a-p).toNat < 8 := by
    rw [BitVec.toNat_sub]
    omega
  exact ite_eq_right disjoint

theorem frame_widen (lo hi lo' hi' : Nat) (m out : Mem)
    (lower : lo ≤ lo') (upper : hi' ≤ hi) (same : Frame lo' hi' m out) :
    Frame lo hi m out := by
  intro a outside
  exact same a (by omega)
end StackMemory

namespace ProcessorDecoder
set_option maxHeartbeats 1000000
attribute [local irreducible] Mem.word Mem.write

-- Shared byte input, stack effects and prologue states of the two LEB128 helpers.
def Bytes (m : Mem) (p : W) : List Byte → Prop
  | [] => True
  | b::xs => m p = b ∧ Bytes m (p+1) xs

def pointers (p : W) : List Byte → List W
  | [] => []
  | _::xs => p::pointers (p+1) xs

def Apart (lo hi : Nat) (p : W) (xs : List Byte) :=
  ∀ a ∈ pointers p xs, a.toNat < lo ∨ hi ≤ a.toNat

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

def Effects (stores bytes words : List W) (e : Event) : Prop :=
  (e.size = 0 ∧ e.isStore = false) ∨
  (e.size = 8 ∧ e.addr ∈ if e.isStore then stores else words) ∨
  (e.size = 1 ∧ e.isStore = false ∧ e.addr ∈ bytes)

def saved (base : W) (s : State) := pushState s (base+1) (s.reg 3)

def reserved (base : W) (s : State) := arithmetic (saved base s) (base+5) 4 (s.reg 4-8) 16 true

def checked (base : W) (s : State) := compareState (reserved base s) (base+8) 64 (s.reg 4-24) (s.reg 15)

def entered (base : W) (s : State) :=
  {testState (checked base s) (base+17) with rip := if s.reg 6 = 0 then base+29 else base+19}

def StackRoom (s : State) : Prop :=
  24 ≤ (s.reg 4).toNat ∧ (s.reg 4).toNat < 2^63 ∧ (s.reg 15).toNat ≤ (s.reg 4).toNat-24

def advance (base : W) (s : State) : State :=
  let s := move s (base+23) 1 (s.reg 7+1)
  let s := move s (base+27) 6 (s.reg 6+(-1))
  {s with rip := base+37}

def zero (base : W) (s : State) : State :=
  let s := ProcessorRun.zeroState s (base+31)
  let s := arithmetic s (base+35) 4 (s.reg 4) 16 false
  let s := popState s (base+36)
  ProcessorRun.retState s

def savedMem (s : State) := s.mem.write (s.reg 4-8) 8 [s.reg 3]

@[simp] theorem entered_mem (base : W) (s : State) : (entered base s).mem = (savedMem s) := by
  rfl

@[simp] theorem entered_r4 (base : W) (s : State) : (entered base s).reg 4 = (s.reg 4-24) := by
  change s.reg 4-8-16 = s.reg 4-24
  bv_omega

@[simp] theorem entered_r3 (base : W) (s : State) : (entered base s).reg 3 = (s.reg 3) := by
  rfl

@[simp] theorem entered_r6 (base : W) (s : State) : (entered base s).reg 6 = (s.reg 6) := by
  rfl

@[simp] theorem entered_r7 (base : W) (s : State) : (entered base s).reg 7 = (s.reg 7) := by
  rfl

@[simp] theorem entered_r15 (base : W) (s : State) : (entered base s).reg 15 = (s.reg 15) := by
  rfl

theorem sub_nat (p : W) (n : Nat) (h : n ≤ p.toNat) :
    (p-BitVec.ofNat 64 n).toNat = p.toNat-n := by
  have pbound := p.isLt
  have nbound : n < 2^64 := by omega
  rw [BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt nbound]
  omega

theorem bytes_frame (m out : Mem) (p : W) (xs : List Byte) (lo hi : Nat)
    (same : StackMemory.Frame lo hi m out) (apart : Apart lo hi p xs)
    (bytes : Bytes m p xs) : Bytes out p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons b xs ih =>
    refine ⟨?_,ih (p+1) (fun a ha => apart a (List.mem_cons_of_mem p ha)) bytes.2⟩
    exact (same p (apart p (by simp [pointers]))).trans bytes.1

theorem saved_word (s : State) : (savedMem s).word (s.reg 4-8) 8 0 = s.reg 3 :=
  ProcessorRun.word_write s.mem (s.reg 4-8) (s.reg 3)

theorem saved_return (s : State) : (savedMem s).word (s.reg 4) 8 0 = s.mem.word (s.reg 4) 8 0 := by
  apply ProcessorRun.word_outside
  intro j hj
  have diff : s.reg 4+BitVec.ofNat 64 j-(s.reg 4-8) = BitVec.ofNat 64 (j+8) := by bv_omega
  rw [diff,BitVec.toNat_ofNat]
  omega

theorem word_above (lo hi : Nat) (m out : Mem) (p : W)
    (same : StackMemory.Frame lo hi m out) (above : hi ≤ p.toNat) (small : p.toNat+8 < 2^64) :
    out.word p 8 0 = m.word p 8 0 := by
  apply StackMemory.frame_word lo hi m out p same
  intro j hj
  right
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  have pj : j < 2^64 := by omega
  rw [Nat.mod_eq_of_lt pj,Nat.mod_eq_of_lt (by omega)]
  omega

end ProcessorDecoder
