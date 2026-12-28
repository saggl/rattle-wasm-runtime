-- SPDX-License-Identifier: Apache-2.0
import Command
import Load

namespace Output
open Command Command.Fault Command.Result
open Integer (ltb)
open List (length)
open Dispatch (Stack)
open Load (Heap)

structure Store where
  memories : List (Nat × Nat × List (List Nat))
  pages_left : Nat
  globals : List Nat
  entries : List (Nat × Nat × List (Nat × Nat))
  output : Option (Nat × List Nat)

private abbrev shared := Store.mk

-- Begin AnTT equations
def write_byte (store : Store) (value : Nat) : Result Store (Fault × Store) :=
    cond (ltb 255 value) (Err (Trap, store))
      (match store.output with
        | none => Err (Unsupported, store)
        | some (limit, bytes) => cond (ltb (length bytes) limit)
            (Ok (shared store.memories store.pages_left store.globals store.entries (some (limit, bytes ++ [ value ]))))
            (Err (Exhausted, store))
      )
-- End AnTT equations

-- wasm::execute::write_byte. The vector allocator precedes this symbol.
def resizeOffset : Int := -147600
def code : List Nat :=
  [0x48, 0x83, 0xec, 0x28, 0x4c, 0x39, 0xfc, 0x0f, 0x8c, 0xb3, 0xfa, 0x00,
   0x00, 0x48, 0x81, 0xfe, 0xff, 0x00, 0x00, 0x00, 0x76, 0x0d, 0xb8, 0x01,
   0x00, 0x00, 0x00, 0x48, 0x8b, 0xd7, 0x48, 0x83, 0xc4, 0x28, 0xc3, 0x48,
   0x8b, 0x4f, 0x58, 0x48, 0x85, 0xc9, 0x75, 0x0d, 0xb8, 0x02, 0x00, 0x00,
   0x00, 0x48, 0x8b, 0xd7, 0x48, 0x83, 0xc4, 0x28, 0xc3, 0x48, 0x8b, 0x57,
   0x68, 0x4c, 0x8b, 0x47, 0x50, 0x49, 0x3b, 0xd0, 0x72, 0x0a, 0x33, 0xc0,
   0x48, 0x8b, 0xd7, 0x48, 0x83, 0xc4, 0x28, 0xc3, 0x4c, 0x8b, 0x47, 0x60,
   0x49, 0x3b, 0xd0, 0x75, 0x62, 0x4c, 0x8b, 0xc2, 0x49, 0xc1, 0xe0, 0x01,
   0x49, 0x83, 0xf8, 0x08, 0x41, 0xbb, 0x08, 0x00, 0x00, 0x00, 0x4d, 0x0f,
   0x42, 0xc3, 0x48, 0x89, 0x3c, 0x24, 0x48, 0x89, 0x74, 0x24, 0x08, 0x48,
   0x89, 0x54, 0x24, 0x10, 0x4c, 0x89, 0x44, 0x24, 0x18, 0x48, 0x8d, 0x7c,
   0x24, 0x20, 0x48, 0x8b, 0xf1, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x49,
   0x8b, 0xc8, 0x41, 0xb8, 0x01, 0x00, 0x00, 0x00, 0xe8, 0xd3, 0xbe, 0xfd,
   0xff, 0x4c, 0x8b, 0xd0, 0x48, 0x8b, 0x3c, 0x24, 0x48, 0x8b, 0x74, 0x24,
   0x08, 0x48, 0x8b, 0x54, 0x24, 0x10, 0x4c, 0x8b, 0x44, 0x24, 0x18, 0x4c,
   0x89, 0x57, 0x58, 0x4c, 0x89, 0x47, 0x60, 0x48, 0x8b, 0x4f, 0x58, 0x40,
   0x88, 0x34, 0x11, 0x48, 0x8d, 0x52, 0x01, 0x48, 0x89, 0x57, 0x68, 0xb8,
   0xff, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xd7, 0x48, 0x83, 0xc4, 0x28, 0xc3]

private inductive Block where
  | enter (maxByte valid invalid : Nat)
  | fault (tag : Nat)
  | sink (present missing : Nat)
  | quota (room full : Nat)
  | capacity (ready grow : Nat)
  | resize (target : Int) (next : Nat)
  | restore (next : Nat)
  | append (tag : Nat)
  deriving DecidableEq

private def forward (next disp : Nat) (k : Nat → Block) :=
  if disp < 128 then some (k (next+disp)) else none

private def grow := [
  0x4c, 0x8b, 0xc2, 0x49, 0xc1, 0xe0, 1,   -- R8 = 2 * RDX
  0x49, 0x83, 0xf8, 8, 0x41, 0xbb, 8, 0, 0, 0, 0x4d, 0x0f, 0x42, 0xc3, -- CMOVB R8,8
  0x48, 0x89, 0x3c, 0x24,                  -- spill RDI, RSI, RDX, R8
  0x48, 0x89, 0x74, 0x24, 8,
  0x48, 0x89, 0x54, 0x24, 16,
  0x4c, 0x89, 0x44, 0x24, 24,
  0x48, 0x8d, 0x7c, 0x24, 32,              -- RDI = &scratch
  0x48, 0x8b, 0xf1,                         -- RSI = old pointer
  0x41, 0xb9, 1, 0, 0, 0,                  -- R9 = 1
  0x49, 0x8b, 0xc8,                         -- RCX = capacity
  0x41, 0xb8, 1, 0, 0, 0]                  -- R8 = 1

private def fetch (bs : List Nat) (pc : Nat) : Option Block :=
  let rest := bs.drop pc
  if rest.take grow.length == grow then
    match rest.drop grow.length with
    | 0xe8 :: a :: b :: c :: d :: _ =>
      let next := pc + grow.length + 5
      let off := BitVec.ofNat 32 (a + 256*(b + 256*(c + 256*d)))
      some (.resize (next + off.toInt) next)
    | _ => none
  else match rest with
  -- SUB RSP,40; CMP RSP,R15; JL overflow; CMP RSI,imm32; JBE
  | 0x48 :: 0x83 :: 0xec :: 40 :: 0x4c :: 0x39 :: 0xfc ::
    0x0f :: 0x8c :: 0xb3 :: 0xfa :: 0 :: 0 :: 0x48 :: 0x81 :: 0xfe :: n :: 0 :: 0 :: 0 ::
    0x76 :: d :: _ => forward (pc+22) d fun t => .enter n t (pc+22)
  -- EAX = tag; RDX = RDI; ADD RSP,40; RET
  | 0xb8 :: t :: 0 :: 0 :: 0 :: 0x48 :: 0x8b :: 0xd7 :: 0x48 :: 0x83 :: 0xc4 :: 40 :: 0xc3 :: _ =>
      some (.fault t)
  | 0x33 :: 0xc0 :: 0x48 :: 0x8b :: 0xd7 :: 0x48 :: 0x83 :: 0xc4 :: 40 :: 0xc3 :: _ =>
      some (.fault 0)
  | 0x48 :: 0x8b :: 0x4f :: 88 :: 0x48 :: 0x85 :: 0xc9 :: 0x75 :: d :: _ =>
      forward (pc+9) d fun t => .sink t (pc+9)
  | 0x48 :: 0x8b :: 0x57 :: 104 :: 0x4c :: 0x8b :: 0x47 :: 80 ::
    0x49 :: 0x3b :: 0xd0 :: 0x72 :: d :: _ => forward (pc+13) d fun t => .quota t (pc+13)
  | 0x4c :: 0x8b :: 0x47 :: 96 :: 0x49 :: 0x3b :: 0xd0 :: 0x75 :: d :: _ =>
      forward (pc+9) d fun t => .capacity t (pc+9)
  -- R10 = RAX; restore all four spills; update pointer and capacity
  | 0x4c :: 0x8b :: 0xd0 :: 0x48 :: 0x8b :: 0x3c :: 0x24 ::
    0x48 :: 0x8b :: 0x74 :: 0x24 :: 8 :: 0x48 :: 0x8b :: 0x54 :: 0x24 :: 16 ::
    0x4c :: 0x8b :: 0x44 :: 0x24 :: 24 :: 0x4c :: 0x89 :: 0x57 :: 88 ::
    0x4c :: 0x89 :: 0x47 :: 96 :: _ => some (.restore (pc+30))
  -- RCX = [RDI+88]; [RCX+RDX] = SIL; ++RDX; [RDI+104] = RDX; return
  | 0x48 :: 0x8b :: 0x4f :: 88 :: 0x40 :: 0x88 :: 0x34 :: 0x11 ::
    0x48 :: 0x8d :: 0x52 :: 1 :: 0x48 :: 0x89 :: 0x57 :: 104 ::
    0xb8 :: t :: 0 :: 0 :: 0 :: 0x48 :: 0x8b :: 0xd7 :: 0x48 :: 0x83 :: 0xc4 :: 40 :: 0xc3 :: _ =>
      some (.append t)
  | _ => none

set_option maxRecDepth 4096
private theorem entry : fetch code 0 = some (.enter 255 35 22) := by decide
private theorem trap : fetch code 22 = some (.fault 1) := by decide
private theorem sink : fetch code 35 = some (.sink 57 44) := by decide
private theorem missing : fetch code 44 = some (.fault 2) := by decide
private theorem quota : fetch code 57 = some (.quota 80 70) := by decide
private theorem full : fetch code 70 = some (.fault 0) := by decide
private theorem capacity : fetch code 80 = some (.capacity 187 89) := by decide
private theorem resize : fetch code 89 = some (.resize resizeOffset 157) := by decide
private theorem restore : fetch code 157 = some (.restore 187) := by decide
private theorem append : fetch code 187 = some (.append 255) := by decide

-- Events record all writes outside the private stack and the complete
-- call to resize_or_abort. The allocator may move the backing vector.
inductive Event where
  | call (target : Int) (rsp ret rdi rsi rdx rcx r8 r9 rax : Nat)
  | word (address value : Nat)
  | byte (address value : Nat)

structure Exit where
  rax : Nat
  rdx : Nat
  pc : Nat
  stack : Stack
  effects : List Event

private def leave (s : Stack) (rdi eax : Nat) (effects : List Event) : Option Exit := do
  let ret :: tail := s.words.drop 5 | none
  return ⟨eax, rdi, ret, ⟨s.rsp+48, tail⟩, effects⟩

private def failAt (bs : List Nat) (pc : Nat) (s : Stack) (rdi : Nat) : Option Exit := do
  let some (.fault tag) := fetch bs pc | none
  leave s rdi tag []

private def push (bs : List Nat) (pc : Nat) (s : Stack) (rdi rsi rdx rcx : Nat)
    (effects : List Event) : Option Exit := do
  let some (.append tag) := fetch bs pc | none
  leave s rdi tag (effects ++ [.byte ((rcx+rdx) % 2^64) (rsi % 256),
    .word ((rdi+104) % 2^64) ((rdx+1) % 2^64)])

-- RDI points to the store. RSI holds the argument. RSP is the caller's
-- before CALL. The callee returns fresh in RAX, preserving the four spills.
def run (bs : List Nat) (h : Heap) (stack : Stack) (ret r15 rdi rsi fresh : Nat) : Option Exit := do
  let some (.enter maxByte valid invalid) := fetch bs 0 | none
  let s : Stack := ⟨stack.rsp-48, List.replicate 5 0 ++ ret :: stack.words⟩
  if s.rsp < r15 then none else
  if rsi > maxByte then failAt bs invalid s rdi else
  let some (.sink present missing) := fetch bs valid | none
  let rcx ← h.word ((rdi+88) % 2^64)
  if rcx = 0 then failAt bs missing s rdi else
  let some (.quota room full) := fetch bs present | none
  let rdx ← h.word ((rdi+104) % 2^64)
  let r8 ← h.word ((rdi+80) % 2^64)
  if rdx ≥ r8 then failAt bs full s rdi else
  let some (.capacity ready grow) := fetch bs room | none
  let r8 ← h.word ((rdi+96) % 2^64)
  if rdx ≠ r8 then
    push bs ready s rdi rsi rdx rcx []
  else
    let some (.resize target resumePC) := fetch bs grow | none
    let doubled := (2*rdx) % 2^64
    let r8 := if doubled < 8 then 8 else doubled
    let call := Event.call target (s.rsp-8) resumePC (s.rsp+32) rcx rdx r8 1 1 fresh
    let spilled := rdi :: rsi :: rdx :: r8 :: s.words.drop 4
    let some (.restore next) := fetch bs resumePC | none
    let rdi :: rsi :: rdx :: r8 :: _ := spilled | none
    -- The pointer reloaded at next is the word just written at RDI+88.
    push bs next s rdi rsi rdx fresh [call, .word ((rdi+88) % 2^64) fresh, .word ((rdi+96) % 2^64) r8]

structure Buffer where
  ptr : Nat
  cap : Nat
  limit : Nat
  bytes : List Nat

def Buffer.size (b : Buffer) := b.bytes.length
def Buffer.nextCap (b : Buffer) := max 8 (2*b.size)
def Buffer.dest (b : Buffer) (fresh : Nat) := if b.size = b.cap then fresh else b.ptr
def Buffer.room (b : Buffer) := if b.size = b.cap then b.nextCap else b.cap

-- A live buffer lies outside the 112-byte store. When the allocator
-- returns it must supply such a buffer with the old contents intact.
def separate (base ptr cap : Nat) :=
  ptr ≠ 0 ∧ ptr + cap ≤ 2^64 ∧ (ptr + cap ≤ base ∨ base + 112 ≤ ptr)

def valid (base fresh : Nat) (b : Buffer) :=
  b.size ≤ b.cap ∧ b.cap < 2^63 ∧ b.limit < 2^64 ∧
  separate base b.ptr b.cap ∧
  (b.size = b.cap → b.size < b.limit → separate base fresh b.nextCap)

def contents (mem : Nat → Option (BitVec 8)) (ptr : Nat) (xs : List Nat) :=
  ∀ i, i < xs.length → (mem (ptr+i)).map BitVec.toNat = xs[i]?

def image (h : Heap) (base : Nat) (b : Buffer) :=
  h.word (base+88) = some b.ptr ∧ h.word (base+104) = some b.size ∧
  h.word (base+80) = some b.limit ∧ h.word (base+96) = some b.cap ∧
  contents h.byte b.ptr b.bytes

def represents (h : Heap) (base fresh : Nat) (s : Store) : Option Buffer → Prop
  | none => s.output = none ∧ h.word (base+88) = some 0
  | some b => s.output = some (b.limit,b.bytes) ∧ image h base b ∧ valid base fresh b

theorem within (base fresh : Nat) (b : Buffer) (layout : valid base fresh b)
    (available : b.size < b.limit) :
    separate base (b.dest fresh) b.room ∧ b.size + 1 ≤ b.room ∧
    b.dest fresh + b.size < 2^64 ∧ b.size + 1 ≤ b.limit := by
  obtain ⟨len, _, _, before, after⟩ := layout
  by_cases full : b.size = b.cap
  · have ok := after full available
    simp only [Buffer.dest, Buffer.room, full, if_true]
    refine ⟨ok, ?_⟩
    have := ok.2.1
    unfold Buffer.nextCap at *
    omega
  · simp only [Buffer.dest, Buffer.room, full, if_false]
    have := before.2.1
    exact ⟨before, by omega⟩

def effects (base fresh rsp x : Nat) (b : Buffer) : List Event :=
  (if b.size = b.cap then
     [.call resizeOffset (rsp-56) 157 (rsp-16) b.ptr b.size b.nextCap 1 1 fresh,
      .word (base+88) fresh, .word (base+96) b.nextCap]
   else []) ++
  [.byte (b.dest fresh + b.size) x, .word (base+104) (b.size+1)]

private def tag : Fault → Nat
  | Exhausted => 0
  | Trap => 1
  | Unsupported => 2

-- Error tags carry the original box and emit no writes. On success
-- the tag is 255 and only the output descriptor and new byte change.
def agrees (stack : Stack) (ret base fresh x : Nat) (s : Store) (buf : Option Buffer)
    (out : Option Exit) : Result Store (Fault × Store) → Prop
  | Err (fault,t) => t = s ∧ out = some ⟨tag fault,base,ret,stack,[]⟩
  | Ok t => ∃ b, buf = some b ∧ x < 256 ∧ b.size < b.limit ∧
      t = {s with output := some (b.limit,b.bytes ++ [x])} ∧
      out = some ⟨255,base,ret,stack,effects base fresh stack.rsp x b⟩

theorem result (h : Heap) (stack : Stack) (ret r15 base fresh : Nat) (x : BitVec 64)
    (s : Store) (buf : Option Buffer) (layout : represents h base fresh s buf)
    (boxed : base + 112 ≤ 2^64) (room : stack.rsp < 2^63 ∧ r15 + 56 ≤ stack.rsp) :
    agrees stack ret base fresh x.toNat s buf (run code h stack ret r15 base x.toNat fresh)
      (write_byte s x.toNat) := by
  have at80 : (base+80) % 2^64 = base+80 := Nat.mod_eq_of_lt (by omega)
  have at88 : (base+88) % 2^64 = base+88 := Nat.mod_eq_of_lt (by omega)
  have at96 : (base+96) % 2^64 = base+96 := Nat.mod_eq_of_lt (by omega)
  have at104 : (base+104) % 2^64 = base+104 := Nat.mod_eq_of_lt (by omega)
  have above : ¬stack.rsp - 48 < r15 := by omega
  have restored : stack.rsp - 48 + 48 = stack.rsp := by omega
  have returned : (Stack.mk stack.rsp stack.words) = stack := rfl
  by_cases large : 255 < x.toNat
  · simp [write_byte, ltb, large, agrees, tag, run, entry, above, failAt, trap, leave, restored, returned]
  cases buf with
  | none =>
    obtain ⟨channel, absent⟩ := layout
    simp [write_byte, ltb, large, agrees, tag, run, entry, above, at88, sink, channel, absent,
      failAt, missing, leave, restored, returned]
  | some b =>
    obtain ⟨channel, ⟨ptr, len, limit, cap, _⟩, ok⟩ := layout
    have capBound := ok.2.1
    have limitBound := ok.2.2.1
    have live := ok.2.2.2.1.1
    have size : length b.bytes = b.size := rfl
    by_cases available : b.size < b.limit
    · have bounded := within base fresh b ok available
      have count : (b.size + 1) % 2^64 = b.size + 1 := Nat.mod_eq_of_lt (by omega)
      have byte : x.toNat % 256 = x.toNat := Nat.mod_eq_of_lt (by omega)
      have dest := Nat.mod_eq_of_lt bounded.2.2.1
      simp only [write_byte, channel, ltb, large, decide_false, cond_false, size,
        available, decide_true, cond_true, agrees]
      refine ⟨b, rfl, by omega, available, rfl, ?_⟩
      have openSlot : ¬b.size ≥ b.limit := by omega
      by_cases grow : b.size = b.cap
      · have double : (2*b.size) % 2^64 = 2*b.size := Nat.mod_eq_of_lt (by omega)
        have capacityNext : (if 2*b.size < 8 then 8 else 2*b.size) = b.nextCap := by
          unfold Buffer.nextCap
          split <;> omega
        have temp : stack.rsp - 48 + 32 = stack.rsp - 16 := by omega
        have nested : stack.rsp - 48 - 8 = stack.rsp - 56 := by omega
        simp only [Buffer.dest, if_pos grow] at dest
        simp [run, entry, above, large, sink, ptr, live, quota, len, limit, at88, at104, at80, at96, openSlot,
          capacity, cap, grow.symm, resize, restore, push, append, leave, restored, returned,
          effects, Buffer.dest, double, capacityNext, temp, nested, dest, byte, count]
      · simp only [Buffer.dest, if_neg grow] at dest
        simp [run, entry, above, large, sink, ptr, live, quota, len, limit, at88, at104, at80, at96, openSlot,
          capacity, cap, grow, push, append, leave, restored, returned, effects,
          Buffer.dest, dest, byte, count]
    · have closed : b.size ≥ b.limit := by omega
      simp [write_byte, ltb, large, channel, size, available, agrees, tag, run, entry, above,
        sink, ptr, live, quota, len, limit, at88, at104, at80, at96, closed, failAt, full, leave, restored, returned]

-- Replay the writes on the descriptor words and disjoint byte storage.
-- On a resize the allocator supplies a new heap, including the copied
-- prefix. Only the limit field must survive from the old descriptor.
def applyEvent (grown : Heap) (h : Heap) : Event → Heap
  | .call .. => grown
  | .word addr v => { h with word := fun a => if a = addr then some v else h.word a }
  | .byte addr v => { h with byte := fun a => if a = addr then some (BitVec.ofNat 8 v) else h.byte a }

private theorem appended (mem : Nat → Option (BitVec 8)) (ptr x : Nat) (xs : List Nat)
    (before : contents mem ptr xs) (byte : x < 256) :
    contents (fun a => if a = ptr + xs.length then some (BitVec.ofNat 8 x) else mem a)
      ptr (xs ++ [x]) := by
  intro i bound
  simp only [List.length_append, List.length_singleton] at bound
  by_cases inside : i < xs.length
  · simp only [List.getElem?_append_left inside, if_neg (show ptr+i ≠ ptr+xs.length by omega)]
    exact before i inside
  · have last : i = xs.length := by omega
    subst i
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp [Nat.mod_eq_of_lt byte]

theorem stored (h grown : Heap) (base fresh rsp x : Nat) (b : Buffer)
    (before : image h base b) (byte : x < 256)
    (copied : b.size = b.cap → grown.word (base+80) = some b.limit ∧
      contents grown.byte fresh b.bytes) :
    image ((effects base fresh rsp x b).foldl (applyEvent grown) h) base
      ⟨b.dest fresh, b.room, b.limit, b.bytes ++ [x]⟩ := by
  obtain ⟨ptr, _, limit, cap, bytes⟩ := before
  by_cases grow : b.size = b.cap
  · obtain ⟨saved, moved⟩ := copied grow
    simp [effects, grow.symm, image, applyEvent, Buffer.dest, Buffer.room, saved]
    constructor
    · simp [Buffer.size]
    exact appended _ _ _ _ moved byte
  · simp [effects, grow, image, applyEvent, Buffer.dest, Buffer.room, ptr, limit, cap]
    constructor
    · simp [Buffer.size]
    exact appended _ _ _ _ bytes byte

end Output
