-- SPDX-License-Identifier: Apache-2.0
import Native
import Arithmetic

namespace Dispatch

open Division

-- Targets relative to the entry of wasm::integer::binary.
def compareOffset : Nat := 352
def binary32Offset : Nat := 656
def binary64Offset : Nat := 1264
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
   0xc4, 0x28, 0xc3, 0x40, 0x80, 0xff, 0x6a, 0x72, 0x59, 0x40, 0x80, 0xff,
   0x78, 0x77, 0x53, 0x44, 0x8b, 0xc6, 0x41, 0x83, 0xe0, 0xff, 0x44, 0x8b,
   0xca, 0x41, 0x83, 0xe1, 0xff, 0x48, 0x89, 0x3c, 0x24, 0x48, 0x89, 0x74,
   0x24, 0x08, 0x48, 0x89, 0x54, 0x24, 0x10, 0x48, 0x89, 0x4c, 0x24, 0x18,
   0x48, 0x8b, 0xf9, 0x49, 0x8b, 0xf0, 0x49, 0x8b, 0xd1, 0xe8, 0x92, 0x01,
   0x00, 0x00, 0x4c, 0x8b, 0xd0, 0x4c, 0x8b, 0xc2, 0x48, 0x8b, 0x3c, 0x24,
   0x48, 0x8b, 0x74, 0x24, 0x08, 0x48, 0x8b, 0x54, 0x24, 0x10, 0x48, 0x8b,
   0x4c, 0x24, 0x18, 0x49, 0x8b, 0xc2, 0x49, 0x8b, 0xd0, 0x48, 0x83, 0xc4,
   0x28, 0xc3, 0x40, 0x80, 0xff, 0x7c, 0x72, 0x23, 0x81, 0xf9, 0x8a, 0x00,
   0x00, 0x00, 0x77, 0x1b, 0x8b, 0xf9, 0x83, 0xef, 0x12, 0xe8, 0xb6, 0x03,
   0x00, 0x00, 0x48, 0x8b, 0xca, 0x48, 0x8b, 0xd0, 0x48, 0x8b, 0xc2, 0x48,
   0x8b, 0xd1, 0x48, 0x83, 0xc4, 0x28, 0xc3, 0x33, 0xc0, 0x48, 0x83, 0xc4,
   0x28, 0xc3]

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

private def reload := [
  0x48, 0x8b, 0x3c, 0x24,                   -- restore rdi,rsi,rdx,rcx
  0x48, 0x8b, 0x74, 0x24, 8,
  0x48, 0x8b, 0x54, 0x24, 16,
  0x48, 0x8b, 0x4c, 0x24, 24]

private def leave := [0x48, 0x83, 0xc4, 0x28, 0xc3]

private def epilogue := [0x4c, 0x8b, 0xd0] ++ reload ++ [
  0x45, 0x0f, 0xb6, 0xd2,                   -- movzx r10d,r10b
  0xb8, 1, 0, 0, 0,                         -- mov eax,1
  0x49, 0x8b, 0xd2] ++ leave                -- mov rdx,r10

-- R10 and R8 protect the status and result across the four reloads.
-- The wide path has no spills and moves both values through RCX and RDX.
private def finish : Width → List Nat
  | .dword => [0x4c,0x8b,0xd0,0x4c,0x8b,0xc2] ++ reload ++
      [0x49,0x8b,0xc2,0x49,0x8b,0xd0] ++ leave
  | .qword => [0x48,0x8b,0xca,0x48,0x8b,0xd0,0x48,0x8b,0xc2,0x48,0x8b,0xd1] ++ leave

private inductive Kind where
  | compare (sign : Nat)
  | binary (width : Width)
  deriving DecidableEq

private structure Call where
  dil : Nat
  kind : Kind
  target : Nat
  returnPC : Nat
  deriving DecidableEq

-- The actual E8 rel32 is forward in all four blocks. Interpret it relative
-- to the next instruction, which is also the address pushed by CALL.
private def relative (pc dil : Nat) (kind : Kind) : Option Call :=
  match caller.drop pc with
  | 0xe8 :: a :: b :: c :: d :: _ =>
    let next := pc + 5
    let offset := a + 256 * (b + 256 * (c + 256 * d))
    if d < 128 then some ⟨dil, kind, next + offset, next⟩ else none
  | _ => none

private def setup (pc ecx : Nat) : Option Call :=
  -- mov rdi,rcx; mov ecx,0x80000000
  let narrow := spills ++ [0x48, 0x8b, 0xf9, 0xb9, 0, 0, 0, 0x80]
  -- mov r8d,ecx; sub r8d,11; spills; mov rdi,r8; movabs rcx,1<<63
  let wide := [0x44, 0x8b, 0xc1, 0x41, 0x83, 0xe8, 11] ++ spills ++
    [0x49, 0x8b, 0xf8, 0x48, 0xb9, 0, 0, 0, 0, 0, 0, 0, 0x80]
  -- MOV into R8D/R9D followed by AND -1 zero-extends the low words.
  let low := [0x44,0x8b,0xc6,0x41,0x83,0xe0,0xff,0x44,0x8b,0xca,0x41,0x83,0xe1,0xff] ++
    spills ++ [0x48,0x8b,0xf9,0x49,0x8b,0xf0,0x49,0x8b,0xd1]
  let full := [0x8b,0xf9,0x83,0xef,18]
  if matchesAt pc narrow then relative (pc + narrow.length) (ecx % 256) (.compare (2^31))
  else if matchesAt pc wide then relative (pc + wide.length) ((ecx + 2^32 - 11) % 256) (.compare (2^63))
  else if matchesAt pc low then relative (pc + low.length) (ecx % 256) (.binary .dword)
  else if matchesAt pc full then relative (pc + full.length) ((ecx + 2^32 - 18) % 256) (.binary .qword)
  else none

-- CMP DIL,imm8 followed by JB or JA. The displacement is measured
-- from the end of that jump, including when it skips the next test.
private def route (op pc : Nat) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
    match caller.drop pc with
    | 0x40 :: 0x80 :: 0xff :: imm :: jump :: disp :: _ =>
      if disp ≥ 128 then none
      else if jump = 0x72 then route op (pc + 6 + (if op < imm then disp else 0)) fuel
      else if jump = 0x77 then route op (pc + 6 + (if op > imm then disp else 0)) fuel
      else none
    -- Last range uses CMP ECX,imm32 after MOVZX ECX,DIL.
    | 0x81 :: 0xf9 :: imm :: 0 :: 0 :: 0 :: 0x77 :: disp :: _ =>
      if disp ≥ 128 then none else route op (pc + 8 + (if op > imm then disp else 0)) fuel
    | _ => some pc

private def entry (op : Nat) : Option Nat :=
  if matchesAt 0 prologue then route op prologue.length 9 else none

private def decode (op : Nat) : Option Call := (entry op).bind (fun pc => setup pc op)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

private theorem narrow : ∀ k : Fin 10,
    decode (70 + k.val) = some ⟨70 + k.val, .compare (2^31), compareOffset, 61⟩ := by decide
private theorem wide : ∀ k : Fin 10,
    decode (81 + k.val) = some ⟨70 + k.val, .compare (2^63), compareOffset, 156⟩ := by decide
private theorem exits : matchesAt 61 epilogue = true ∧ matchesAt 156 epilogue = true := by decide

private theorem low : ∀ k : Fin 15,
    decode (106 + k.val) = some ⟨106 + k.val, .binary .dword, binary32Offset, 254⟩ := by decide
private theorem full : ∀ k : Fin 15,
    decode (124 + k.val) = some ⟨106 + k.val, .binary .qword, binary64Offset, 314⟩ := by decide
private theorem finishes :
    matchesAt 254 (finish .dword) = true ∧ matchesAt 314 (finish .qword) = true := by decide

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

-- Division and remainder may return RAX = 0. No payload is observable
-- on that path. The other paths forward the zero-extended value in RDX.
def tagged (value : Option Nat) (out : Exit) : Prop :=
  match value with
  | none => out.rax = 0
  | some bits => out.rax = 1 ∧ out.rdx = bits

private def resume (w : Width) (s : Stack) (value : Option Nat) (out : Exit) : Prop :=
  match s.words with
  | pc :: _ :: _ :: _ :: _ :: _ :: tail =>
    matchesAt pc (finish w) ∧ tagged value out ∧ out.stack = ⟨s.rsp + 8 + 40, tail⟩
  | _ => False

-- The callee's 24-byte frame and nested CALL are local to the
-- checked arithmetic blocks. Reserve both even on paths without DIV.
def arithmeticRoom (stack : Stack) (limit : Nat) :=
  stack.rsp < 2^63 ∧ limit + 80 ≤ stack.rsp

private def destination (w : Width) := w.select binary32Offset binary64Offset

-- RDI is the full incoming register. Only DIL selects the operation.
-- Non-input registers and flags can be arbitrary on entry to the leaf.
def Returns (s : Stack) (limit pad : Nat) (r : Native.Regs) (rdi x y : Nat) (out : Exit) :=
  let op := rdi % 256
  match decode op with
  | some ⟨dil, .compare sign, target, pc⟩ =>
    limit ≤ s.rsp - 40 ∧ target = compareOffset ∧
    ∃ value, Native.Returns Native.code
      {r with dil := dil, rsi := x, rdx := y, rcx := sign} value ∧
      pop (push s pc rdi x y op pad) value = some out
  | some ⟨dil, .binary w, target, pc⟩ =>
    -- Four unused slots on the wide path have no live values.
    let frame := if w = Width.dword then push s pc rdi x y op pad else push s pc pad pad pad pad pad
    limit ≤ s.rsp - 40 ∧ limit + 8 ≤ frame.rsp - 24 ∧ target = destination w ∧
    ∃ value, Arithmetic.run w dil (BitVec.ofNat w.bits x) (BitVec.ofNat w.bits y) = some value ∧
      resume w frame value out
  | none => entry op = some 331 ∧ matchesAt 331 (0x33 :: 0xc0 :: leave) ∧
    limit ≤ s.rsp - 40 ∧ out.rax = 0 ∧ out.stack = Stack.mk (s.rsp - 40 + 40) s.words

variable (s : Stack) (limit pad : Nat) (r : Native.Regs) (rdi : Nat)

private theorem through (ok : room s limit) (op sign pc : Nat)
    (path : decode (rdi % 256) = some ⟨op, .compare sign, compareOffset, pc⟩)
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

private theorem arithmetic (ok : arithmeticRoom s limit) (w : Width) (k pc : Nat)
    (bound : k < 15)
    (path : decode (rdi % 256) = some ⟨106 + k, .binary w, destination w, pc⟩)
    (exit : matchesAt pc (finish w) = true) (x y : Nat) (out : Exit) :
    Returns s limit pad r rdi x y out ↔
      tagged (Integer.arithmetic w.bits w.sign (106 + k)
        (BitVec.ofNat w.bits x).toNat (BitVec.ofNat w.bits y).toNat) out ∧ out.stack = s := by
  obtain ⟨_, space⟩ := ok
  have guard : limit ≤ s.rsp - 40 := by omega
  have nested : limit + 8 ≤ s.rsp - 40 - 8 - 24 := by omega
  have reset : s.rsp - 40 - 8 + 8 + 40 = s.rsp := by omega
  cases w <;> simp [Returns, path, guard, nested, Arithmetic.result _ k bound,
    push, resume, exit, reset]

theorem arithmetic32 (ok : arithmeticRoom s limit) (k : Nat) (bound : k < 15)
    (opcode : rdi % 256 = 106 + k) (x y : BitVec 64) (out : Exit) :
    Returns s limit pad r rdi x.toNat y.toNat out ↔
      tagged (Integer.binary_integer (106 + k) x.toNat y.toNat) out ∧ out.stack = s := by
  rw [Integer.i32 _ _ _ (by omega) (by omega)]
  exact arithmetic s limit pad r rdi ok .dword k 254 bound
    (by rw [opcode]; exact low ⟨k, bound⟩) finishes.1 _ _ out

theorem arithmetic64 (ok : arithmeticRoom s limit) (k : Nat) (bound : k < 15)
    (opcode : rdi % 256 = 124 + k) (x y : BitVec 64) (out : Exit) :
    Returns s limit pad r rdi x.toNat y.toNat out ↔
      tagged (Integer.binary_integer (124 + k) x.toNat y.toNat) out ∧ out.stack = s := by
  rw [Integer.i64 _ _ _ (by omega) (by omega), show 124 + k - 18 = 106 + k by omega,
    arithmetic s limit pad r rdi ok .qword k 314 bound
      (by rw [opcode]; exact full ⟨k, bound⟩) finishes.2]
  simp [Width.bits, Width.select, Integer.run, Width.sign]

private def inside (op lo hi : Nat) := decide (lo ≤ op ∧ op ≤ hi)

set_option maxHeartbeats 4500000 in
private theorem other : ∀ i : Fin 256,
    (inside i.val 70 79 || inside i.val 81 90 || inside i.val 106 120 || inside i.val 124 138)
      = false → entry i.val = some 331 := by decide

private theorem successTag (result : Option Nat) (out : Exit)
    (value : Nat) (eq : result = some value) :
    (out.rax = 1 ∧ result = some out.rdx ∧ out.stack = s) ↔
      tagged result out ∧ out.stack = s := by
  simp [eq, tagged, eq_comm, and_assoc]

-- Cover every DIL value, including codes outside the four supported ranges.
-- Only the i32 comparison path requires zero extension on entry.
theorem result (ok : arithmeticRoom s limit) (x y : BitVec 64)
    (narrowed : 70 ≤ rdi % 256 ∧ rdi % 256 ≤ 79 → x.toNat < 2^32 ∧ y.toNat < 2^32)
    (out : Exit) :
    Returns s limit pad r rdi x.toNat y.toNat out ↔
      tagged (Integer.binary_integer (rdi % 256) x.toNat y.toNat) out ∧ out.stack = s := by
  have space : room s limit := ⟨ok.1, by have := ok.2; omega⟩
  let op := rdi % 256
  by_cases a : 70 ≤ op ∧ op ≤ 79
  · let k := op - 70
    have h : rdi % 256 = 70 + k := by change op = _; unfold k; omega
    have hk : k < 10 := by unfold k; omega
    have path := i32 s limit pad r rdi space k hk h
      (BitVec.ofNat 32 x.toNat) (BitVec.ofNat 32 y.toNat) out
    obtain ⟨sx, sy⟩ := narrowed a
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt sx, Nat.mod_eq_of_lt sy] at path
    have fact := Integer.relation32 k (BitVec.ofNat 32 x.toNat) (BitVec.ofNat 32 y.toNat) hk
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt sx, Nat.mod_eq_of_lt sy] at fact
    rw [h, path]
    exact successTag s _ _ _ fact
  by_cases b : 81 ≤ op ∧ op ≤ 90
  · let k := op - 81
    have h : rdi % 256 = 81 + k := by change op = _; unfold k; omega
    have hk : k < 10 := by unfold k; omega
    rw [h, i64 s limit pad r rdi space k hk h]
    exact successTag s _ _ _ (Integer.relation64 k x y hk)
  by_cases c : 106 ≤ op ∧ op ≤ 120
  · have h : rdi % 256 = 106 + (op - 106) := by change op = _; omega
    rw [h]
    exact arithmetic32 s limit pad r rdi ok _ (by omega) h _ _ _
  by_cases d : 124 ≤ op ∧ op ≤ 138
  · have h : rdi % 256 = 124 + (op - 124) := by change op = _; omega
    rw [h]
    exact arithmetic64 s limit pad r rdi ok _ (by omega) h _ _ _
  have bad : entry op = some 331 := other ⟨op, Nat.mod_lt _ (by decide)⟩
    (by simp [inside, a, b, c, d])
  have noCall : decode op = none := by rw [decode, bad]; rfl
  have failed : Integer.binary_integer op x.toNat y.toNat = none := by
    simp [Integer.binary_integer, Integer.leb, cond_eq_if, a, b, c, d]
  have exit : matchesAt 331 (0x33 :: 0xc0 :: leave) = true := by decide
  have guard : limit ≤ s.rsp - 40 := by have := ok.2; omega
  have reset : s.rsp - 40 + 40 = s.rsp := by have := ok.2; omega
  unfold op at noCall failed bad
  simp [Returns, noCall, failed, tagged, bad, exit, reset, guard]

end Dispatch
