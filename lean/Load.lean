-- SPDX-License-Identifier: Apache-2.0
import Dispatch

namespace Load
open Integer (eqb leb)

private def get_or (xs : List α) (n : Nat) (fallback : α) := xs[n]?.getD fallback

-- Begin AnTT equations
def read_byte (pages : List (List Nat)) (addr : Nat) : Nat := get_or (get_or pages (addr / 65536) []) (addr % 65536) 0

def load_bytes : Nat → List (List Nat) → Nat → Bool → Option Nat
  | 0, pages, addr, signed =>
    let b := read_byte pages addr
    some (cond (signed && leb 128 b) ((b + 2 ^ 64 - 256) % 2 ^ 64) b)
  | n+1, pages, addr, signed =>
    let b := read_byte pages addr
    cond (eqb n 0) (some (cond (signed && leb 128 b) ((b + 2 ^ 64 - 256) % 2 ^ 64) b))
      (cond (eqb addr (2 ^ 32 - 1)) none
        (match (load_bytes n pages (addr + 1) signed) with
          | none => none
          | some high => some (((high * 256) % 2 ^ 64 + b) % 2 ^ 64)
        ))
-- End AnTT equations

-- wasm::memory::load. All program counters are offsets from its entry.
def code : List Nat :=
  [0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x48, 0x83, 0xec, 0x08, 0x4c, 0x39,
   0xfc, 0x0f, 0x8c, 0x9d, 0xb4, 0x00, 0x00, 0x8b, 0xd2, 0x44, 0x8b, 0xc9,
   0x45, 0x0f, 0xb6, 0xd0, 0x8b, 0xda, 0xc1, 0xeb, 0x10, 0x48, 0x3b, 0xde,
   0x0f, 0x83, 0xae, 0x00, 0x00, 0x00, 0x48, 0x8d, 0x1c, 0x5b, 0x4c, 0x8b,
   0x24, 0xdf, 0x48, 0x8b, 0x5c, 0xdf, 0x10, 0x44, 0x8b, 0xea, 0x41, 0x81,
   0xe5, 0xff, 0xff, 0x00, 0x00, 0x4c, 0x3b, 0xeb, 0x0f, 0x83, 0x95, 0x00,
   0x00, 0x00, 0x43, 0x0f, 0xb6, 0x2c, 0x2c, 0x83, 0xf9, 0x01, 0x77, 0x2f,
   0x45, 0x84, 0xc0, 0x74, 0x14, 0x48, 0x8d, 0x8d, 0x00, 0xff, 0xff, 0xff,
   0x48, 0x81, 0xfd, 0x80, 0x00, 0x00, 0x00, 0x48, 0x0f, 0x42, 0xcd, 0xeb,
   0x03, 0x48, 0x8b, 0xcd, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xd1,
   0x48, 0x83, 0xc4, 0x08, 0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3, 0x83,
   0xfa, 0xff, 0x75, 0x0d, 0x33, 0xc0, 0x48, 0x83, 0xc4, 0x08, 0x41, 0x5d,
   0x41, 0x5c, 0x5d, 0x5b, 0xc3, 0x83, 0xc2, 0x01, 0x41, 0x8b, 0xc9, 0x83,
   0xe9, 0x01, 0x4d, 0x8b, 0xc2, 0xe8, 0x5a, 0xff, 0xff, 0xff, 0x48, 0x8b,
   0xca, 0x48, 0x8b, 0xd0, 0x83, 0xfa, 0x01, 0x74, 0x0d, 0x33, 0xc0, 0x48,
   0x83, 0xc4, 0x08, 0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3, 0x48, 0x8b,
   0xd1, 0x48, 0xc1, 0xe2, 0x08, 0x48, 0x03, 0xd5, 0xb8, 0x01, 0x00, 0x00,
   0x00, 0x48, 0x83, 0xc4, 0x08, 0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3,
   0x33, 0xed, 0xe9, 0x70, 0xff, 0xff, 0xff, 0x33, 0xed, 0xe9, 0x69, 0xff,
   0xff, 0xff]

private inductive Block where
  | enter (shift absent next : Nat)
  | page (mask short next : Nat)
  | byte (next : Nat)
  | zero (next : Nat)
  | width (last more : Nat)
  | sign (unsigned signed : Nat)
  | extend (next : Nat)
  | copy (next : Nat)
  | ok
  | check (overflow more : Nat)
  | fail
  | call (target ret : Nat)
  | resume (failed success : Nat)
  | combine (shift : Nat)
  deriving DecidableEq

private def back (next low : Nat) (k : Nat → Block) :=
  if 256 ≤ next + low then some (k (next + low - 256)) else none

private def short (next d : Nat) (k : Nat → Block) :=
  if d < 128 then some (k (next + d)) else none

-- Each return block includes ADD RSP,8; POP R13,R12,RBP,RBX; RET.
private def fetch (bs : List Nat) (pc : Nat) : Option Block :=
  match bs.drop pc with
  -- Save the caller, check R15, take EDX, ECX and R8B, shift EBX and compare with RSI.
  | 0x53 :: 0x55 :: 0x41 :: 0x54 :: 0x41 :: 0x55 :: 0x48 :: 0x83 :: 0xec :: 8 ::
    0x4c :: 0x39 :: 0xfc :: 0x0f :: 0x8c :: 0x9d :: 0xb4 :: 0 :: 0 ::
    0x8b :: 0xd2 :: 0x44 :: 0x8b :: 0xc9 :: 0x45 :: 0x0f :: 0xb6 :: 0xd0 ::
    0x8b :: 0xda :: 0xc1 :: 0xeb :: k :: 0x48 :: 0x3b :: 0xde ::
    0x0f :: 0x83 :: d :: 0 :: 0 :: 0 :: _ => some (.enter (k % 32) (pc+42+d) (pc+42))
  -- LEA RBX,[RBX+RBX*2]; load [RDI+RBX*8] and [RDI+RBX*8+16];
  -- MOV R13D,EDX; AND R13D,imm32; CMP R13,RBX; JAE.
  | 0x48 :: 0x8d :: 0x1c :: 0x5b :: 0x4c :: 0x8b :: 0x24 :: 0xdf ::
    0x48 :: 0x8b :: 0x5c :: 0xdf :: 16 :: 0x44 :: 0x8b :: 0xea ::
    0x41 :: 0x81 :: 0xe5 :: lo :: hi :: 0 :: 0 :: 0x4c :: 0x3b :: 0xeb ::
    0x0f :: 0x83 :: d :: 0 :: 0 :: 0 :: _ => some (.page (lo+256*hi) (pc+32+d) (pc+32))
  | 0x43 :: 0x0f :: 0xb6 :: 0x2c :: 0x2c :: _ => some (.byte (pc+5))
  | 0x33 :: 0xed :: 0xe9 :: d :: 255 :: 255 :: 255 :: _ => back (pc+7) d .zero
  | 0x83 :: 0xf9 :: 1 :: 0x77 :: d :: _ => short (pc+5) d (.width (pc+5))
  | 0x45 :: 0x84 :: 0xc0 :: 0x74 :: d :: _ => short (pc+5) d fun t => .sign t (pc+5)
  -- LEA RCX,[RBP-256]; CMP RBP,128; CMOVB RCX,RBP; JMP.
  | 0x48 :: 0x8d :: 0x8d :: 0 :: 255 :: 255 :: 255 :: 0x48 :: 0x81 :: 0xfd ::
    128 :: 0 :: 0 :: 0 :: 0x48 :: 0x0f :: 0x42 :: 0xcd :: 0xeb :: d :: _ =>
      short (pc+20) d .extend
  | 0x48 :: 0x8b :: 0xcd :: _ => some (.copy (pc+3))
  | 0xb8 :: 1 :: 0 :: 0 :: 0 :: 0x48 :: 0x8b :: 0xd1 ::
    0x48 :: 0x83 :: 0xc4 :: 8 :: 0x41 :: 0x5d :: 0x41 :: 0x5c :: 0x5d :: 0x5b :: 0xc3 :: _ =>
      some .ok
  | 0x83 :: 0xfa :: 255 :: 0x75 :: d :: _ => short (pc+5) d (.check (pc+5))
  | 0x33 :: 0xc0 :: 0x48 :: 0x83 :: 0xc4 :: 8 ::
    0x41 :: 0x5d :: 0x41 :: 0x5c :: 0x5d :: 0x5b :: 0xc3 :: _ => some .fail
  -- ADD EDX,1; MOV ECX,R9D; SUB ECX,1; MOV R8,R10; CALL rel32.
  | 0x83 :: 0xc2 :: 1 :: 0x41 :: 0x8b :: 0xc9 :: 0x83 :: 0xe9 :: 1 ::
    0x4d :: 0x8b :: 0xc2 :: 0xe8 :: d :: 255 :: 255 :: 255 :: _ =>
      back (pc+17) d fun t => .call t (pc+17)
  | 0x48 :: 0x8b :: 0xca :: 0x48 :: 0x8b :: 0xd0 :: 0x83 :: 0xfa :: 1 :: 0x74 :: d :: _ =>
      short (pc+11) d (.resume (pc+11))
  | 0x48 :: 0x8b :: 0xd1 :: 0x48 :: 0xc1 :: 0xe2 :: k :: 0x48 :: 0x03 :: 0xd5 ::
    0xb8 :: 1 :: 0 :: 0 :: 0 :: 0x48 :: 0x83 :: 0xc4 :: 8 ::
    0x41 :: 0x5d :: 0x41 :: 0x5c :: 0x5d :: 0x5b :: 0xc3 :: _ => some (.combine (k%64))
  | _ => none

set_option maxRecDepth 4096
private theorem entry : fetch code 0 = some (.enter 16 216 42) := by decide
private theorem page : fetch code 42 = some (.page 65535 223 74) := by decide
private theorem byte : fetch code 74 = some (.byte 79) := by decide
private theorem width : fetch code 79 = some (.width 84 131) := by decide
private theorem sign : fetch code 84 = some (.sign 109 89) := by decide
private theorem extend : fetch code 89 = some (.extend 112) := by decide
private theorem copy : fetch code 109 = some (.copy 112) := by decide
private theorem success : fetch code 112 = some .ok := by decide
private theorem check : fetch code 131 = some (.check 136 149) := by decide
private theorem overflow : fetch code 136 = some .fail := by decide
private theorem call : fetch code 149 = some (.call 0 166) := by decide
private theorem resume : fetch code 166 = some (.resume 177 190) := by decide
private theorem fail : fetch code 177 = some .fail := by decide
private theorem combine : fetch code 190 = some (.combine 8) := by decide
private theorem absent : fetch code 216 = some (.zero 79) := by decide
private theorem shortPage : fetch code 223 = some (.zero 79) := by decide

-- Read-only heap, separate from the writable stack. A missing physical
-- read is a fault, whereas an absent backing page denotes a logical zero.
structure Heap where
  word : Nat → Option Nat
  byte : Nat → Option (BitVec 8)

structure Page where
  ptr : Nat
  data : List (BitVec 8)

def contents (ps : List Page) := ps.map fun p => p.data.map BitVec.toNat

structure Layout (h : Heap) (base : Nat) (ps : List Page) : Prop where
  table : base + 24 * ps.length < 2^64
  page : ∀ i p, ps[i]? = some p →
    h.word (base + 24*i) = some p.ptr ∧
    h.word (base + 24*i + 16) = some p.data.length ∧
    p.ptr + p.data.length < 2^64 ∧
    ∀ j b, p.data[j]? = some b → h.byte (p.ptr+j) = some b

abbrev Read := Nat × Nat

def allowed (base : Nat) (ps : List Page) (r : Read) : Prop :=
  (base ≤ r.1 ∧ r.1 + r.2 ≤ base + 24*ps.length) ∨
    ∃ p ∈ ps, p.ptr ≤ r.1 ∧ r.1 + r.2 ≤ p.ptr + p.data.length

structure Saved where
  rbx : Nat
  rbp : Nat
  r12 : Nat
  r13 : Nat

private structure Operand where
  pc : Nat
  regs : Saved
  reads : List Read

private def peek (bs : List Nat) (h : Heap) (saved : Saved) (base len edx : Nat) :
    Option Operand := do
  let some (.enter k miss next) := fetch bs 0 | none
  let index := edx >>> k
  if index ≥ len then
    let some (.zero pc) := fetch bs miss | none
    return ⟨pc, ⟨index, 0, saved.r12, saved.r13⟩, []⟩
  let some (.page mask skip hit) := fetch bs next | none
  let slot := (base + (index + index*2)*8) % 2^64
  let size := (slot + 16) % 2^64
  let ptr ← h.word slot
  let n ← h.word size
  let off := edx &&& mask
  let fields := [(slot,8), (size,8)]
  if off ≥ n then
    let some (.zero pc) := fetch bs skip | none
    return ⟨pc, ⟨n, 0, ptr, off⟩, fields⟩
  let some (.byte pc) := fetch bs hit | none
  let atByte := (ptr + off) % 2^64
  let b ← h.byte atByte
  return ⟨pc, ⟨n, b.toNat, ptr, off⟩, fields ++ [(atByte,1)]⟩

private theorem readable (layout : Layout h base ps) (saved : Saved) (addr : Nat) :
    ∃ a, peek code h saved base ps.length addr = some a ∧ a.pc = 79 ∧
      a.regs.rbp = read_byte (contents ps) addr ∧ ∀ r ∈ a.reads, allowed base ps r := by
  let i := addr / 65536
  let j := addr % 65536
  have mask : addr &&& 65535 = j := Nat.and_pow_two_sub_one_eq_mod addr 16
  have shift : addr >>> 16 = i := Nat.shiftRight_eq_div_pow addr 16
  simp only [peek, entry, pure_bind, shift, page, mask, read_byte, get_or, contents,
    List.getElem?_map]
  by_cases outside : i ≥ ps.length
  · have no : ps[addr/65536]? = none := List.getElem?_eq_none outside
    simp [outside, absent, no]
  have lt : i < ps.length := by omega
  let p := ps[i]
  have get : ps[i]? = some p := List.getElem?_eq_getElem lt
  have present : ps[addr/65536]? = some p := get
  obtain ⟨ptr, size, range, data⟩ := layout.page i p get
  have table := layout.table
  have slot : (base + (i+i*2)*8) % 2^64 = base + 24*i := by omega
  have endSlot : (base + 24*i + 16) % 2^64 = base + 24*i + 16 := by omega
  have a : allowed base ps (base + 24*i, 8) := Or.inl (by simp only; omega)
  have b : allowed base ps (base + 24*i + 16, 8) := Or.inl (by simp only; omega)
  simp only [outside, if_false, slot, endSlot, ptr, size, pure_bind, present, Option.map_some,
    Option.getD_some, List.getElem?_map]
  by_cases empty : j ≥ p.data.length
  · have no : p.data[addr%65536]? = none := List.getElem?_eq_none empty
    simp [empty, no, shortPage, -Prod.forall, List.forall_mem_cons, a, b]
  have small : j < p.data.length := by omega
  have hit : p.data[j]? = some p.data[j] := List.getElem?_eq_getElem small
  have found : p.data[addr%65536]? = some p.data[j] := hit
  have c : allowed base ps (p.ptr+j, 1) :=
    Or.inr ⟨p, List.getElem_mem lt, by simp only; omega⟩
  simp [empty, byte, Nat.mod_eq_of_lt (show p.ptr+j < 2^64 by omega), data _ _ hit, found,
    -Prod.forall, List.forall_mem_cons, a, b, c]

-- The ABI uses EAX=1 with the value in RDX, or EAX=0 with RDX ignored.
-- The outer Option of run describes whether the model completed.
structure Exit where
  value : Option Nat
  saved : Saved
  pc : Nat
  stack : Dispatch.Stack
  reads : List Read

-- CALL, four saved words and eight unused bytes. The stack records
-- only live words, so the unused slot contributes to RSP only.
private def push (s : Dispatch.Stack) (ret : Nat) (r : Saved) : Dispatch.Stack :=
  ⟨s.rsp - 48, r.r13 :: r.r12 :: r.rbp :: r.rbx :: ret :: s.words⟩

private def pop (s : Dispatch.Stack) (v : Option Nat) (reads : List Read) : Option Exit :=
  match s.words with
  | r13 :: r12 :: rbp :: rbx :: pc :: tail =>
    some ⟨v, ⟨rbx,rbp,r12,r13⟩, pc, ⟨s.rsp + 48, tail⟩, reads⟩
  | _ => none

private theorem restore (s : Dispatch.Stack) (ret : Nat) (r : Saved)
    (room : 48 ≤ s.rsp) (v : Option Nat) (reads : List Read) :
    pop (push s ret r) v reads = some ⟨v,r,ret,s,reads⟩ := by
  simp [pop, push, Nat.sub_add_cancel room]

private def last (bs : List Nat) (pc rbp : Nat) (signed : Bool) : Option Nat := do
  let some (.sign lo hi) := fetch bs pc | none
  let (next, rcx) ← if signed then do
    let some (.extend next) := fetch bs hi | none
    let rcx := (rbp + 2^64 - 256) % 2^64
    pure (next, if rbp < 128 then rbp else rcx)
  else do
    let some (.copy next) := fetch bs lo | none
    pure (next, rbp)
  let some .ok := fetch bs next | none
  return rcx

private theorem finalByte (b : Nat) (signed : Bool) :
    last code 84 b signed =
      some (cond (signed && leb 128 b) ((b + 2^64 - 256) % 2^64) b) := by
  by_cases lo : b < 128
  · have hi : ¬ 128 ≤ b := by omega
    cases signed <;> simp [last, sign, extend, copy, success, leb, cond_eq_if, lo, hi]
  · have hi : 128 ≤ b := by omega
    cases signed <;> simp [last, sign, extend, copy, success, leb, cond_eq_if, lo, hi]

-- The recursion budget is internal to the model. The address, width
-- and flag arguments are the values in EDX, ECX and R8B respectively.
def run (bs : List Nat) (h : Heap) (base len limit : Nat) (signed : Bool) :
    Nat → Dispatch.Stack → Nat → Saved → Nat → Nat → Option Exit
  | 0, _, _, _, _, _ => none
  | fuel+1, s, ret, saved, addr, n => do
    guard (limit + 48 ≤ s.rsp)
    let frame := push s ret saved
    let a ← peek bs h saved base len addr
    let some (.width stop more) := fetch bs a.pc | none
    if n ≤ 1 then
      let v ← last bs stop a.regs.rbp signed
      pop frame (some v) a.reads
    else
      let some (.check bad next) := fetch bs more | none
      if addr = 2^32 - 1 then
        let some .fail := fetch bs bad | none
        pop frame none a.reads
      else
        let some (.call 0 pc) := fetch bs next | none
        let out ← run bs h base len limit signed fuel frame pc a.regs ((addr+1) % 2^32) (n-1)
        let some (.resume failed ok) := fetch bs out.pc | none
        let reads := a.reads ++ out.reads
        match out.value with
        | none =>
          let some .fail := fetch bs failed | none
          pop out.stack none reads
        | some rcx =>
          let some (.combine k) := fetch bs ok | none
          let rdx := (rcx * 2^k) % 2^64
          pop out.stack (some ((rdx + out.saved.rbp) % 2^64)) reads

theorem result (layout : Layout h base ps) (signed : Bool) (fuel : Nat)
    (s : Dispatch.Stack) (ret limit addr n : Nat) (saved : Saved)
    (address : addr < 2^32) (size : n < 2^32) (user : s.rsp < 2^63)
    (budget : max 1 n ≤ fuel) (space : limit + 48 * max 1 n ≤ s.rsp) :
    ∃ reads, run code h base ps.length limit signed fuel s ret saved addr n =
      some ⟨load_bytes n (contents ps) addr signed, saved, ret, s, reads⟩ ∧
      ∀ r ∈ reads, allowed base ps r := by
  induction fuel generalizing s ret saved addr n with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨a, read, pc, value, safe⟩ := readable layout saved addr
    have room : limit + 48 ≤ s.rsp := by omega
    have rest := restore s ret saved (by omega)
    simp only [run, guard, room, if_true, pure_bind, Option.bind_eq_bind, Option.some_bind, read, pc, width]
    by_cases small : n ≤ 1
    · refine ⟨a.reads, ?_, safe⟩
      have cases : n = 0 ∨ n = 1 := by omega
      rcases cases with rfl | rfl <;>
        simp [value, finalByte, load_bytes, eqb, rest]
    have big : n = n-1+1 := by omega
    have more : n - 1 ≠ 0 := by omega
    have step : load_bytes n (contents ps) addr signed =
        if addr = 2^32 - 1 then none else
          match load_bytes (n-1) (contents ps) (addr+1) signed with
          | none => none
          | some x => some (((x*256) % 2^64 + read_byte (contents ps) addr) % 2^64) := by
      conv => lhs; rw [big, load_bytes]
      simp [eqb, more, cond_eq_if]
    by_cases stop : addr = 2^32 - 1
    · exact ⟨a.reads, by rw [step]; simp [small, check, stop, overflow, rest], safe⟩
    obtain ⟨reads, recurse, within⟩ := ih (push s ret saved) 166 (addr+1) (n-1) a.regs
      (by omega) (by omega) (by simp only [push]; omega) (by omega) (by simp only [push]; omega)
    refine ⟨a.reads ++ reads, ?_, List.forall_mem_append.mpr ⟨safe, within⟩⟩
    simp only [small, if_false, check, pure_bind, Option.bind_eq_bind, Option.some_bind, stop, call,
      Nat.mod_eq_of_lt (show addr+1 < 2^32 by omega), recurse, resume, step]
    cases load_bytes (n-1) (contents ps) (addr+1) signed <;> simp [fail, combine, value, rest]

-- Failure indicates a 32-bit address wrap. It is independent of the
-- physical page lengths. The caller checks the logical memory size.
theorem within (pages : List (List Nat)) (signed : Bool) (addr n : Nat)
    (address : addr < 2^32) :
    (load_bytes n pages addr signed).isSome = true ↔ addr + n ≤ 2^32 := by
  induction n generalizing addr with
  | zero => simp [load_bytes]; omega
  | succ n ih =>
    by_cases zero : n = 0
    · simp [load_bytes, eqb, zero]; omega
    by_cases last : addr = 2^32 - 1
    · rw [load_bytes]
      simp only [eqb, cond_eq_if, beq_iff_eq, zero, last, if_false, if_true]
      simp; omega
    have again := ih (addr+1) (by omega)
    rw [load_bytes]
    simp only [eqb, cond_eq_if, beq_iff_eq, zero, last, if_false]
    cases h : load_bytes n pages (addr+1) signed <;> simp [h] at again ⊢ <;> omega

end Load
