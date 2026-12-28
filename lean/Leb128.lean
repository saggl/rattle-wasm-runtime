-- SPDX-License-Identifier: Apache-2.0
import CycleCode

namespace Leb128
open Integer (ltb)
open List (drop)
open Transfer (rel)
open Invocation (Memory)

-- Begin AnTT equations
def extend : Nat → Option (Nat × Nat) → Option (Nat × Nat)
  | _, none => none
  | byte, some (high, size) => some (byte - 128 + 128 * high, size + 1)

def unsigned : Nat → List Nat → Option (Nat × Nat)
  | _, [] => none
  | limit, byte :: rest =>
    cond (ltb byte 128)
      (cond (ltb byte limit) (some (byte, 1)) none)
      (cond (ltb 128 limit) (extend byte (unsigned (limit / 128) rest)) none)

def u32_prefix : List Nat → Option (Nat × Nat) := unsigned (2 ^ 32)

def read_u32 (input : List Nat) : Option (Nat × List Nat) :=
    match (u32_prefix input) with
      | none => none
      | some (value, width) => some (value, drop width input)
-- End AnTT equations

-- Relative to wasm::execute::instruction.
def decodeOffset : Int := -49552
private def origin := CycleCode.origin + CycleCode.instructionOffset + decodeOffset

def code : List Nat :=
  [0x53, 0x48, 0x83, 0xec, 0x10, 0x4c, 0x39, 0xfc, 0x0f, 0x8c, 0x62, 0xb3,
   0x01, 0x00, 0x48, 0x85, 0xf6, 0x74, 0x0a, 0x48, 0x8d, 0x4f, 0x01, 0x48,
   0x8d, 0x76, 0xff, 0xeb, 0x08, 0x33, 0xc0, 0x48, 0x83, 0xc4, 0x10, 0x5b,
   0xc3, 0x0f, 0xb6, 0x1f, 0x81, 0xfb, 0x80, 0x00, 0x00, 0x00, 0x73, 0x20,
   0x48, 0x3b, 0xda, 0x72, 0x08, 0x33, 0xc0, 0x48, 0x83, 0xc4, 0x10, 0x5b,
   0xc3, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xd3, 0xb9, 0x01, 0x00,
   0x00, 0x00, 0x48, 0x83, 0xc4, 0x10, 0x5b, 0xc3, 0x48, 0x81, 0xfa, 0x80,
   0x00, 0x00, 0x00, 0x77, 0x08, 0x33, 0xc0, 0x48, 0x83, 0xc4, 0x10, 0x5b,
   0xc3, 0x48, 0xc1, 0xea, 0x07, 0x48, 0x8b, 0xf9, 0xe8, 0x93, 0xff, 0xff,
   0xff, 0x48, 0x8b, 0xf1, 0x48, 0x8b, 0xca, 0x48, 0x8b, 0xd0, 0x83, 0xfa,
   0x01, 0x74, 0x22, 0x33, 0xc0, 0x48, 0x83, 0xc4, 0x10, 0x5b, 0xc3, 0x81,
   0xeb, 0x80, 0x00, 0x00, 0x00, 0xc1, 0xe2, 0x07, 0x03, 0xd3, 0x48, 0x8d,
   0x4e, 0x01, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x83, 0xc4, 0x10, 0x5b,
   0xc3, 0x8b, 0xd1, 0xeb, 0xe2]

private def leave := [0x48,0x83,0xc4,16,0x5b,0xc3]
private def reject := [0x33,0xc0] ++ leave
private def tag := [0xb8,1,0,0,0]

private def block :=
  [0x53,0x48,0x83,0xec,16,0x4c,0x39,0xfc,0x0f,0x8c] ++ rel 14 (Transfer.overflowOffset-origin) ++
  [0x48,0x85,0xf6,0x74,29-19,0x48,0x8d,0x4f,1,0x48,0x8d,0x76,255,0xeb,37-29] ++ reject ++
  [0x0f,0xb6,0x1f,0x81,0xfb,128,0,0,0,0x73,80-48,0x48,0x3b,0xda,0x72,61-53] ++ reject ++
  tag ++ [0x48,0x8b,0xd3,0xb9,1,0,0,0] ++ leave ++
  [0x48,0x81,0xfa,128,0,0,0,0x77,97-89] ++ reject ++
  [0x48,0xc1,0xea,7,0x48,0x8b,0xf9,0xe8] ++ rel 109 0 ++
  [0x48,0x8b,0xf1,0x48,0x8b,0xca,0x48,0x8b,0xd0,0x83,0xfa,1,0x74,157-123] ++ reject ++
  [0x81,0xeb,128,0,0,0,0xc1,0xe2,7,0x03,0xd3,0x48,0x8d,0x4e,1] ++ tag ++ leave ++
  [0x8b,0xd1,0xeb,256+131-161]

private theorem matched : block = code := by decide

-- A normal return represents EAX = 0 or EAX = 1 with EDX and RCX
-- holding the value and width. The outer option tracks stack overflow.
private def decode (m : Memory) (limit : Nat) :
    Nat → Nat → Nat → Nat → Option (Option (Nat × Nat))
  | sp, _, 0, _ => if limit+32 ≤ sp then some none else none
  | sp, ptr, n+1, bound => do
    guard (limit+32 ≤ sp)
    let b := (m.raw ptr).toNat
    if b < 128 then return if b < bound then some (b,1) else none
    if bound ≤ 128 then return none
    let some (x,size) ← decode m limit (sp-32) ((ptr+1)%2^64) n (bound/128)
      | return none
    return some (((128*x)%2^32 + (b-128))%2^32,(size+1)%2^64)

def run (m : Memory) (limit sp ptr n : Nat) := do
  guard (block = code ∧ sp < 2^63)
  decode m limit sp ptr n (2^32)

private def fits (bound n : Nat) : Option (Nat × Nat) → Prop
  | none => True
  | some (x,k) => x < bound ∧ 0 < k ∧ k ≤ n

private theorem correct (m : Memory) (limit : Nat) (xs : List (BitVec 8))
    (sp ptr bound fuel : Nat)
    (data : Constant.slice m.byte ptr xs) (safe : ptr + xs.length < 2^64)
    (size : bound ≤ 2^32) (bits : bound ≤ 128^(fuel+1))
    (space : limit + 32*(fuel+1) ≤ sp) :
    decode m limit sp ptr xs.length bound = some (unsigned bound (xs.map BitVec.toNat)) ∧
    fits bound xs.length (unsigned bound (xs.map BitVec.toNat)) := by
  induction xs generalizing sp ptr bound fuel with
  | nil =>
    simp [decode, unsigned, fits, show limit+32 ≤ sp by omega]
  | cons b xs ih =>
    obtain ⟨byte,tail⟩ := data
    have read : m.raw ptr = b := Option.some.inj byte
    rw [List.length_cons] at safe
    simp only [List.map_cons,List.length_cons,decode,unsigned,read,guard,
      show limit+32 ≤ sp by omega,if_true,pure_bind,ltb]
    by_cases small : b.toNat < 128
    · by_cases inside : b.toNat < bound <;> simp [small,inside,fits]
    rw [if_neg small,decide_eq_false small,cond_false]
    by_cases last : bound ≤ 128
    · simp [last,Nat.not_lt.mpr last,fits]
    cases fuel with
    | zero => simp at bits; omega
    | succ k =>
      rw [Nat.pow_succ] at bits
      obtain ⟨ran,ok⟩ := ih (sp-32) (ptr+1) (bound/128) k tail
        (by omega) (by omega) (by omega) (by omega)
      simp only [if_neg last,decide_eq_true (Nat.lt_of_not_ge last),cond_true,
        Nat.mod_eq_of_lt (by omega : ptr+1 < 2^64),ran,Option.bind_eq_bind,Option.some_bind]
      cases h : unsigned (bound/128) (xs.map BitVec.toNat) with
      | none => simp [extend,fits]
      | some val =>
        obtain ⟨x,n⟩ := val
        rw [h] at ok
        obtain ⟨high,_,len⟩ := ok
        have byteRange : b.toNat < 256 := b.isLt
        simp only [extend,fits,Nat.mod_eq_of_lt (by omega : 128*x < 2^32),
          Nat.mod_eq_of_lt (by omega : 128*x+(b.toNat-128) < 2^32),
          Nat.mod_eq_of_lt (by omega : n+1 < 2^64)]
        exact ⟨by rw [Nat.add_comm (128*x)]; rfl,by omega,by omega,by omega⟩

theorem result (m : Memory) (limit sp ptr : Nat) (bs : List Nat)
    (data : Compare.bytes m.byte ptr bs) (space : limit+160 ≤ sp) (user : sp < 2^63) :
    run m limit sp ptr bs.length = some (u32_prefix bs) ∧
    ∀ x k, u32_prefix bs = some (x,k) → x < 2^32 ∧ 0 < k ∧ k ≤ bs.length := by
  obtain ⟨room,xs,read,rfl⟩ := data
  rw [List.length_map] at room ⊢
  obtain ⟨done,small⟩ := correct m limit xs sp ptr (2^32) 4 read room (by decide) (by decide) space
  constructor
  · simp [run,guard,matched,user,done,u32_prefix]
  · intro x k h
    unfold u32_prefix at h
    rw [h] at small
    exact small

end Leb128
