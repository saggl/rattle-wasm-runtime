-- SPDX-License-Identifier: Apache-2.0
import Native

namespace Dispatch

-- The two comparison paths of wasm::integer::binary, up to the
-- first arithmetic case. Both addresses are relative to its entry.
def compareOffset : Nat := 352
def caller : List Nat :=
  [0x48, 0x83, 0xec, 0x28, 0x4c, 0x39, 0xfc, 0x0f, 0x8c, 0xe3, 0xa6, 0x00,
   0x00, 0x40, 0x0f, 0xb6, 0xcf, 0x40, 0x80, 0xff, 0x46, 0x72, 0x4d, 0x40,
   0x80, 0xff, 0x4f, 0x77, 0x47, 0x48, 0x89, 0x3c, 0x24, 0x48, 0x89, 0x74,
   0x24, 0x08, 0x48, 0x89, 0x54, 0x24, 0x10, 0x48, 0x89, 0x4c, 0x24, 0x18,
   0x48, 0x8b, 0xf9, 0xb9, 0x00, 0x00, 0x00, 0x80, 0xe8, 0x23, 0x01, 0x00,
   0x00, 0x4c, 0x8b, 0xd0, 0x48, 0x8b, 0x3c, 0x24, 0x48, 0x8b, 0x74, 0x24,
   0x08, 0x48, 0x8b, 0x54, 0x24, 0x10, 0x48, 0x8b, 0x4c, 0x24, 0x18, 0x45,
   0x0f, 0xb6, 0xd2, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x49, 0x8b, 0xd2, 0x48,
   0x83, 0xc4, 0x28, 0xc3, 0x40, 0x80, 0xff, 0x51, 0x72, 0x59, 0x40, 0x80,
   0xff, 0x5a, 0x77, 0x53, 0x44, 0x8b, 0xc1, 0x41, 0x83, 0xe8, 0x0b, 0x48,
   0x89, 0x3c, 0x24, 0x48, 0x89, 0x74, 0x24, 0x08, 0x48, 0x89, 0x54, 0x24,
   0x10, 0x48, 0x89, 0x4c, 0x24, 0x18, 0x49, 0x8b, 0xf8, 0x48, 0xb9, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0xe8, 0xc4, 0x00, 0x00, 0x00,
   0x4c, 0x8b, 0xd0, 0x48, 0x8b, 0x3c, 0x24, 0x48, 0x8b, 0x74, 0x24, 0x08,
   0x48, 0x8b, 0x54, 0x24, 0x10, 0x48, 0x8b, 0x4c, 0x24, 0x18, 0x45, 0x0f,
   0xb6, 0xd2, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x49, 0x8b, 0xd2, 0x48, 0x83,
   0xc4, 0x28, 0xc3]

-- Match whole basic blocks. Every path to the comparison has the same
-- four spills and the same return sequence. A different encoding, a
-- branch outside the supported paths or a missing RET fails decoding.
private def matchesAt (pc : Nat) (bs : List Nat) : Bool :=
  ((caller.drop pc).take bs.length == bs)

private def prologue := [
  0x48, 0x83, 0xec, 0x28,                   -- sub rsp,40
  0x4c, 0x39, 0xfc,                         -- cmp rsp,r15
  0x0f, 0x8c, 0xe3, 0xa6, 0, 0,             -- jl _overflow
  0x40, 0x0f, 0xb6, 0xcf]                   -- movzx ecx,dil

private def spills := [
  0x48, 0x89, 0x3c, 0x24,                   -- [rsp]    <- rdi
  0x48, 0x89, 0x74, 0x24, 8,                -- [rsp+8]  <- rsi
  0x48, 0x89, 0x54, 0x24, 16,               -- [rsp+16] <- rdx
  0x48, 0x89, 0x4c, 0x24, 24]               -- [rsp+24] <- rcx

private def epilogue := [
  0x4c, 0x8b, 0xd0,                         -- mov r10,rax
  0x48, 0x8b, 0x3c, 0x24,                   -- restore rdi,rsi,rdx,rcx
  0x48, 0x8b, 0x74, 0x24, 8,
  0x48, 0x8b, 0x54, 0x24, 16,
  0x48, 0x8b, 0x4c, 0x24, 24,
  0x45, 0x0f, 0xb6, 0xd2,                   -- movzx r10d,r10b
  0xb8, 1, 0, 0, 0,                         -- mov eax,1
  0x49, 0x8b, 0xd2,                         -- mov rdx,r10
  0x48, 0x83, 0xc4, 0x28, 0xc3]             -- add rsp,40; ret

private structure Call where
  dil : Nat
  rcx : Nat
  target : Nat
  returnPC : Nat
  deriving DecidableEq

-- The actual E8 rel32 is forward in both blocks. Interpret it relative
-- to the next instruction, which is also the address pushed by CALL.
private def relative (pc dil rcx : Nat) : Option Call :=
  match caller.drop pc with
  | 0xe8 :: a :: b :: c :: d :: _ =>
    let next := pc + 5
    let offset := a + 256 * (b + 256 * (c + 256 * d))
    if d < 128 then some ⟨dil, rcx, next + offset, next⟩ else none
  | _ => none

private def setup (pc ecx : Nat) : Option Call :=
  -- mov rdi,rcx; mov ecx,0x80000000
  let narrow := spills ++ [0x48, 0x8b, 0xf9, 0xb9, 0, 0, 0, 0x80]
  -- mov r8d,ecx; sub r8d,11; spills; mov rdi,r8; movabs rcx,1<<63
  let wide := [0x44, 0x8b, 0xc1, 0x41, 0x83, 0xe8, 11] ++ spills ++
    [0x49, 0x8b, 0xf8, 0x48, 0xb9, 0, 0, 0, 0, 0, 0, 0, 0x80]
  if matchesAt pc narrow then relative (pc + narrow.length) (ecx % 256) (2^31)
  else if matchesAt pc wide then relative (pc + wide.length) ((ecx + 2^32 - 11) % 256) (2^63)
  else none

-- CMP DIL,imm8 followed by JB or JA. The displacement is measured
-- from the end of that jump, including when it skips the next test.
private def route (op pc : Nat) : Nat → Option Call
  | 0 => none
  | fuel + 1 =>
    match caller.drop pc with
    | 0x40 :: 0x80 :: 0xff :: imm :: jump :: disp :: _ =>
      if disp ≥ 128 then none
      else if jump = 0x72 then route op (pc + 6 + (if op < imm then disp else 0)) fuel
      else if jump = 0x77 then route op (pc + 6 + (if op > imm then disp else 0)) fuel
      else none
    | _ => setup pc op

private def decode (op : Nat) : Option Call :=
  if matchesAt 0 prologue then route op prologue.length 5 else none

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

private theorem narrow : ∀ k : Fin 10,
    decode (70 + k.val) = some ⟨70 + k.val, 2^31, compareOffset, 61⟩ := by decide
private theorem wide : ∀ k : Fin 10,
    decode (81 + k.val) = some ⟨70 + k.val, 2^63, compareOffset, 156⟩ := by decide
private theorem exits : matchesAt 61 epilogue = true ∧ matchesAt 156 epilogue = true := by decide

-- Model the live stack in 8-byte slots, with the top first. Locations
-- below the final RSP are dead. Return PCs are relative to the symbol.
-- The caller owns 40 bytes and CALL pushes one more word.
structure Stack where
  rsp : Nat
  words : List Nat

structure Exit where
  rax : Nat
  rdx : Nat
  stack : Stack

def room (stack : Stack) (limit : Nat) :=
  stack.rsp < 2^63 ∧ limit + 48 ≤ stack.rsp

private def push (s : Stack) (pc rdi rsi rdx rcx pad : Nat) : Stack :=
  ⟨s.rsp - 40 - 8, pc :: rdi :: rsi :: rdx :: rcx :: pad :: s.words⟩

-- The four restored registers are dead for this observation. R10
-- carries the leaf's RAX across the restores, then MOVZX narrows it.
private def pop (s : Stack) (rax : Nat) : Option Exit :=
  match s.words with
  | pc :: _ :: _ :: _ :: _ :: _ :: tail =>
    if matchesAt pc epilogue then some ⟨1, rax % 256, ⟨s.rsp + 8 + 40, tail⟩⟩ else none
  | _ => none

-- RDI is the full incoming register. Only DIL selects the operation.
-- Non-input registers and flags can be arbitrary on entry to the leaf.
def Returns (s : Stack) (limit pad : Nat) (r : Native.Regs) (rdi x y : Nat) (out : Exit) :=
  let op := rdi % 256
  match decode op with
  | none => False
  | some site =>
    limit ≤ s.rsp - 40 ∧ site.target = compareOffset ∧
    ∃ value, Native.Returns Native.code
      {r with dil := site.dil, rsi := x, rdx := y, rcx := site.rcx} value ∧
      pop (push s site.returnPC rdi x y op pad) value = some out

variable (s : Stack) (limit pad : Nat) (r : Native.Regs) (rdi : Nat)

private theorem through (ok : room s limit) (op sign pc : Nat)
    (path : decode (rdi % 256) = some ⟨op, sign, compareOffset, pc⟩)
    (exit : matchesAt pc epilogue = true) (x y : Nat) (spec : Option Nat)
    (b : Bool) (fact : spec = some (cond b 1 0))
    (leaf : ∀ v, Native.Returns Native.code
      {r with dil := op, rsi := x, rdx := y, rcx := sign} v ↔ spec = some v)
    (out : Exit) :
    Returns s limit pad r rdi x y out ↔ out.rax = 1 ∧ spec = some out.rdx ∧ out.stack = s := by
  obtain ⟨_, space⟩ := ok
  have guard : limit ≤ s.rsp - 40 := by omega
  have reset : s.rsp - 40 - 8 + 8 + 40 = s.rsp := by omega
  cases out
  cases b <;> simp [Returns, path, guard, leaf, fact, pop, push, exit, reset, eq_comm] <;>
    intros <;> exact eq_comm

theorem i32 (ok : room s limit) (k : Nat) (bound : k < 10) (opcode : rdi % 256 = 70 + k)
    (x y : BitVec 32) (out : Exit) :
    Returns s limit pad r rdi x.toNat y.toNat out ↔
      out.rax = 1 ∧ Integer.binary_integer (70 + k) x.toNat y.toNat = some out.rdx ∧
      out.stack = s := by
  exact through s limit pad r rdi ok (70 + k) (2^31) 61
    (by rw [opcode]; exact narrow ⟨k, bound⟩) exits.1 x.toNat y.toNat _
    (Integer.relation k x y) (Integer.relation32 k x y bound) (Native.i32 r k x y bound) out

theorem i64 (ok : room s limit) (k : Nat) (bound : k < 10) (opcode : rdi % 256 = 81 + k)
    (x y : BitVec 64) (out : Exit) :
    Returns s limit pad r rdi x.toNat y.toNat out ↔
      out.rax = 1 ∧ Integer.binary_integer (81 + k) x.toNat y.toNat = some out.rdx ∧
      out.stack = s := by
  exact through s limit pad r rdi ok (70 + k) (2^63) 156
    (by rw [opcode]; exact wide ⟨k, bound⟩) exits.2 x.toNat y.toNat _
    (Integer.relation k x y) (Integer.relation64 k x y bound) (Native.i64 r k x y bound) out

#print axioms i32
#print axioms i64

end Dispatch
