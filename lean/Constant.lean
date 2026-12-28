-- SPDX-License-Identifier: Apache-2.0
import Dispatch

namespace Constant
open Dispatch

-- wasm::integer::constant, relative to the function entry.
def code : List Nat :=
  [0x53, 0x48, 0x83, 0xec, 0x10, 0x4c, 0x39, 0xfc, 0x0f, 0x8c, 0x12, 0x18,
   0x01, 0x00, 0x48, 0x85, 0xf6, 0x74, 0x0a, 0x48, 0x8d, 0x4f, 0x01, 0x48,
   0x8d, 0x76, 0xff, 0xeb, 0x08, 0x33, 0xc0, 0x48, 0x83, 0xc4, 0x10, 0x5b,
   0xc3, 0x0f, 0xb6, 0x1f, 0x48, 0x83, 0xfb, 0x40, 0x73, 0x09, 0x48, 0x8b,
   0xc3, 0x48, 0x83, 0xc4, 0x10, 0x5b, 0xc3, 0x48, 0x81, 0xfb, 0x80, 0x00,
   0x00, 0x00, 0x73, 0x0d, 0x48, 0x8d, 0x53, 0x80, 0x48, 0x8b, 0xc2, 0x48,
   0x83, 0xc4, 0x10, 0x5b, 0xc3, 0x48, 0x8b, 0xf9, 0xe8, 0xab, 0xff, 0xff,
   0xff, 0x4c, 0x8b, 0xd0, 0x49, 0xc1, 0xe2, 0x07, 0x48, 0x8d, 0x5b, 0x80,
   0x4c, 0x03, 0xd3, 0x49, 0x8b, 0xc2, 0x48, 0x83, 0xc4, 0x10, 0x5b, 0xc3]

-- Decode the exact basic blocks, including the displacements measured
-- from the end of each branch. The overflow path is outside the model.
private inductive Block where
  | enter (empty nonempty : Nat)
  | advance (load : Nat)
  | zero
  | load (threshold small large : Nat)
  | positive
  | compare (threshold small large : Nat)
  | negative
  | call (target next : Nat)
  | combine (shift : Nat)
  deriving DecidableEq

private def forward (next disp : Nat) (k : Nat → Block) :=
  if disp < 128 then some (k (next + disp)) else none

private def fetch (bs : List Nat) (pc : Nat) : Option Block :=
  match bs.drop pc with
  -- PUSH RBX; SUB RSP,16; CMP RSP,R15; JL overflow; TEST RSI,RSI; JE
  | 0x53 :: 0x48 :: 0x83 :: 0xec :: 16 :: 0x4c :: 0x39 :: 0xfc ::
    0x0f :: 0x8c :: 0x12 :: 0x18 :: 1 :: 0 :: 0x48 :: 0x85 :: 0xf6 :: 0x74 :: d :: _ =>
      forward (pc + 19) d fun target => .enter target (pc + 19)
  -- LEA RCX,[RDI+1]; LEA RSI,[RSI-1]; JMP
  | 0x48 :: 0x8d :: 0x4f :: 1 :: 0x48 :: 0x8d :: 0x76 :: 0xff :: 0xeb :: d :: _ =>
      forward (pc + 10) d .advance
  -- XOR EAX,EAX; ADD RSP,16; POP RBX; RET
  | 0x33 :: 0xc0 :: 0x48 :: 0x83 :: 0xc4 :: 16 :: 0x5b :: 0xc3 :: _ => some .zero
  -- MOVZX EBX,byte [RDI]; CMP RBX,imm8; JAE
  | 0x0f :: 0xb6 :: 0x1f :: 0x48 :: 0x83 :: 0xfb :: n :: 0x73 :: d :: _ =>
      if n < 128 then forward (pc + 9) d (.load n (pc + 9)) else none
  -- MOV RAX,RBX; restore and return
  | 0x48 :: 0x8b :: 0xc3 :: 0x48 :: 0x83 :: 0xc4 :: 16 :: 0x5b :: 0xc3 :: _ => some .positive
  -- CMP RBX,imm32; JAE
  | 0x48 :: 0x81 :: 0xfb :: n :: 0 :: 0 :: 0 :: 0x73 :: d :: _ =>
      forward (pc + 9) d (.compare n (pc + 9))
  -- LEA RDX,[RBX-128]; MOV RAX,RDX; restore and return
  | 0x48 :: 0x8d :: 0x53 :: 0x80 :: 0x48 :: 0x8b :: 0xc2 ::
    0x48 :: 0x83 :: 0xc4 :: 16 :: 0x5b :: 0xc3 :: _ => some .negative
  -- MOV RDI,RCX; CALL rel32 (negative displacement)
  | 0x48 :: 0x8b :: 0xf9 :: 0xe8 :: a :: b :: c :: d :: _ =>
      let next := pc + 8
      let raw := a + 256 * (b + 256 * (c + 256 * d))
      if d ≥ 128 ∧ next + raw ≥ 2^32 then some (.call (next + raw - 2^32) next) else none
  -- MOV R10,RAX; SHL R10,imm8; LEA RBX,[RBX-128]; ADD R10,RBX;
  -- MOV RAX,R10; restore and return
  | 0x4c :: 0x8b :: 0xd0 :: 0x49 :: 0xc1 :: 0xe2 :: k ::
    0x48 :: 0x8d :: 0x5b :: 0x80 :: 0x4c :: 0x03 :: 0xd3 ::
    0x49 :: 0x8b :: 0xc2 :: 0x48 :: 0x83 :: 0xc4 :: 16 :: 0x5b :: 0xc3 :: _ =>
      some (.combine (k % 64))
  | _ => none

set_option maxRecDepth 4096
private theorem entry : fetch code 0 = some (.enter 29 19) := by decide
private theorem advance : fetch code 19 = some (.advance 37) := by decide
private theorem empty : fetch code 29 = some .zero := by decide
private theorem load : fetch code 37 = some (.load 64 46 55) := by decide
private theorem positive : fetch code 46 = some .positive := by decide
private theorem compare : fetch code 55 = some (.compare 128 64 77) := by decide
private theorem negative : fetch code 64 = some .negative := by decide
private theorem call : fetch code 77 = some (.call 0 85) := by decide
private theorem combine : fetch code 85 = some (.combine 7) := by decide

abbrev Memory := Nat → Option (BitVec 8)

structure Exit where
  rax : Nat
  rbx : Nat
  pc : Nat
  stack : Stack
  reads : List Nat

-- Start just before CALL. The return address and saved RBX occupy
-- two words. The 16 bytes reserved by SUB RSP are never read.
private def push (s : Stack) (pc rbx : Nat) : Stack :=
  ⟨s.rsp - 32, rbx :: pc :: s.words⟩

private def pop (s : Stack) (rax : Nat) (reads : List Nat) : Option Exit :=
  match s.words with
  | rbx :: pc :: tail => some ⟨rax, rbx, pc, ⟨s.rsp + 32, tail⟩, reads⟩
  | _ => none

private def sub128 (rbx : Nat) := (rbx + 2^64 - 128) % 2^64

-- RSI is the recursion measure. The only load is a single byte at RDI.
-- Memory is read-only and disjoint from the writable stack.
def run (bs : List Nat) (mem : Memory) (limit : Nat) (s : Stack) (ret rbx rdi : Nat) :
    Nat → Option Exit
  | 0 => do
    let some (.enter ifEmpty _) := fetch bs 0 | none
    guard (limit + 32 ≤ s.rsp)
    let some .zero := fetch bs ifEmpty | none
    pop (push s ret rbx) 0 []
  | n+1 => do
    let some (.enter _ next) := fetch bs 0 | none
    guard (limit + 32 ≤ s.rsp)
    let frame := push s ret rbx
    let some (.advance pc) := fetch bs next | none
    let rcx := (rdi + 1) % 2^64
    let some (.load lo small large) := fetch bs pc | none
    let byte ← mem rdi
    let b := byte.toNat
    if b < lo then
      let some .positive := fetch bs small | none
      pop frame b [rdi]
    else
      let some (.compare hi last more) := fetch bs large | none
      if b < hi then
        let some .negative := fetch bs last | none
        pop frame (sub128 b) [rdi]
      else
        let some (.call 0 resume) := fetch bs more | none
        let out ← run bs mem limit frame resume b rcx n
        let some (.combine k) := fetch bs out.pc | none
        let r10 := (out.rax * 2^k) % 2^64
        pop out.stack ((r10 + sub128 out.rbx) % 2^64) (rdi :: out.reads)

def slice (mem : Memory) (ptr : Nat) : List (BitVec 8) → Prop
  | [] => True
  | b :: rest => mem ptr = some b ∧ slice mem (ptr+1) rest

def readBytes (mem : Memory) (ptr : Nat) : Nat → Option (List (BitVec 8))
  | 0 => some []
  | n+1 => do
    let x ← mem ptr
    let xs ← readBytes mem (ptr+1) n
    return x :: xs

theorem readable (mem : Memory) (ptr : Nat) (xs : List (BitVec 8))
    (ok : slice mem ptr xs) :
    readBytes mem ptr xs.length = some xs := by
  induction xs generalizing ptr with
  | nil => rfl
  | cons x xs ih => simp [readBytes, ok.1, ih _ ok.2]

def accesses (ptr : Nat) : List (BitVec 8) → List Nat
  | [] => []
  | b :: rest => ptr :: (if b.toNat < 128 then [] else accesses (ptr+1) rest)

def frames : List (BitVec 8) → Nat
  | [] => 1
  | b :: rest => if b.toNat < 128 then 1 else frames rest + 1

private theorem restore (s : Stack) (ret rbx value : Nat) (reads : List Nat)
    (room : 32 ≤ s.rsp) :
    pop (push s ret rbx) value reads = some ⟨value, rbx, ret, s, reads⟩ := by
  simp [pop, push, Nat.sub_add_cancel room]

private theorem high (b : BitVec 8) (ge : ¬ b.toNat < 128) :
    sub128 b.toNat = b.toNat - 128 := by
  have small := b.isLt
  unfold sub128
  rw [show b.toNat + 2^64 - 128 = b.toNat - 128 + 2^64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

theorem result (mem : Memory) (limit ret : Nat) (xs : List (BitVec 8))
    (s : Stack) (rbx ptr : Nat) (readable : slice mem ptr xs)
    (bounds : ptr + xs.length < 2^64) (user : s.rsp < 2^63)
    (space : limit + 32 * frames xs ≤ s.rsp) :
    run code mem limit s ret rbx ptr xs.length =
      some ⟨Integer.constant_bits (xs.map BitVec.toNat), rbx, ret, s, accesses ptr xs⟩ := by
  induction xs generalizing s ret rbx ptr with
  | nil =>
    simp [frames] at space
    simp [run, entry, empty, guard, space, restore s ret rbx _ _ (by omega),
      Integer.constant_bits, accesses]
  | cons b xs ih =>
    obtain ⟨head, tail⟩ := readable
    simp only [List.length_cons] at bounds
    simp only [frames] at space
    have room : limit + 32 ≤ s.rsp := by split at space <;> omega
    have restoreHere := restore s ret rbx (room := by omega)
    simp only [List.length_cons, run, entry, advance, load, head, guard, room,
      if_true, pure_bind, Option.bind_some, List.map_cons, Integer.constant_bits,
      Integer.ltb, cond_eq_if, decide_eq_true_eq, accesses]
    by_cases small : b.toNat < 64
    · have last : b.toNat < 128 := by omega
      simp [small, last, positive, restoreHere]
    by_cases last : b.toNat < 128
    · simp [small, last, compare, negative, sub128, restoreHere]
    · simp only [last, if_false] at space
      have recurse := ih 85 (push s ret rbx) b.toNat (ptr+1) tail
        (by omega) (by unfold push; simp only; omega) (by unfold push; simp only; omega)
      simp [small, last, compare, call, Nat.mod_eq_of_lt (show ptr+1 < 2^64 by omega),
        recurse, combine, high b last, restoreHere]

theorem within (xs : List (BitVec 8)) (ptr addr : Nat) (read : addr ∈ accesses ptr xs) :
    ptr ≤ addr ∧ addr < ptr + xs.length := by
  induction xs generalizing ptr with
  | nil => simp [accesses] at read
  | cons b rest ih =>
    simp only [accesses, List.mem_cons] at read
    simp only [List.length_cons]
    rcases read with rfl | later
    · omega
    split at later
    · simp at later
    · have h := ih (ptr+1) later
      omega

-- Signed LEB128, including padded encodings. Only the terminal group
-- has to fit a possibly shorter signed field. No modular operations
-- occur in the mathematical value of the encoding.
def fits (bits : Nat) (z : Int) :=
  let half : Int := 2 ^ (bits - 1)
  (-half) ≤ z ∧ z < half

inductive Signed : Nat → List (BitVec 8) → Int → Prop where
  | pos (b : BitVec 8) : 0 < bits → b.toNat < 64 → fits bits b.toNat →
      Signed bits [b] b.toNat
  | neg (b : BitVec 8) : 0 < bits → 64 ≤ b.toNat → b.toNat < 128 →
      fits bits (b.toNat - 128 : Int) → Signed bits [b] (b.toNat - 128 : Int)
  | group (b : BitVec 8) : 7 < bits → 128 ≤ b.toNat → Signed (bits - 7) rest z →
      Signed bits (b :: rest) (Int.ofNat (b.toNat - 128) + 128 * z)

private theorem decoded (h : Signed bits xs z) :
    frames xs ≤ (bits + 6) / 7 ∧
    (Integer.constant_bits (xs.map BitVec.toNat) : Int) = z % (2^64 : Int) := by
  induction h with
  | pos b _ small _ =>
    have last : b.toNat < 128 := by omega
    constructor
    · simp [frames, last]; omega
    · simp only [List.map_cons, Integer.constant_bits, Integer.ltb, cond_eq_if,
        decide_eq_true_eq, small, if_true]
      exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
  | neg b _ high last _ =>
    have large : ¬ b.toNat < 64 := by omega
    constructor
    · simp [frames, last]; omega
    · simp only [List.map_cons, Integer.constant_bits, Integer.ltb, cond_eq_if,
        decide_eq_true_eq, large, if_false, last, if_true]
      rw [Int.ofNat_emod, Int.ofNat_sub (by omega), Int.ofNat_add]
      simp only [Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl,
        show ((128 : Nat) : Int) = 128 from rfl]
      rw [show (b.toNat : Int) + 2^64 - 128 = (b.toNat - 128 : Int) + 2^64 by omega]
      rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]
  | @group bits rest z b _ more _ ih =>
    have again : ¬ b.toNat < 128 := by omega
    have large : ¬ b.toNat < 64 := by omega
    constructor
    · simp [frames, again]; omega
    · simp only [List.map_cons, Integer.constant_bits, Integer.ltb, cond_eq_if,
        decide_eq_true_eq, large, again, if_false]
      rw [Int.ofNat_emod, Int.ofNat_add, Int.ofNat_emod, Int.ofNat_mul, ih.2]
      change ((z % 2^64 * 128 % 2^64 + (↑(b.toNat - 128) : Int)) % 2^64) = _
      rw [Int.emod_add_emod, Int.add_comm, Int.mul_comm]
      rw [Int.add_emod, Int.mul_emod, Int.emod_emod]
      rw [Int.add_emod (Int.ofNat (b.toNat - 128)) (128 * z), Int.mul_emod 128 z]
      rfl

theorem signed (mem : Memory) (limit ret : Nat) (s : Stack) (rbx ptr : Nat)
    (encoding : Signed bits xs z) (readable : slice mem ptr xs)
    (bounds : ptr + xs.length < 2^64) (user : s.rsp < 2^63)
    (space : limit + 32 * ((bits + 6) / 7) ≤ s.rsp) :
    run code mem limit s ret rbx ptr xs.length =
      some ⟨(BitVec.ofInt 64 z).toNat, rbx, ret, s, accesses ptr xs⟩ := by
  obtain ⟨size, value⟩ := decoded encoding
  rw [result mem limit ret xs s rbx ptr readable bounds user (by omega)]
  have eq : Integer.constant_bits (xs.map BitVec.toNat) = (BitVec.ofInt 64 z).toNat := by
    rw [BitVec.toNat_ofInt, ← Int.ofNat_inj, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    exact value
  rw [eq]

end Constant
