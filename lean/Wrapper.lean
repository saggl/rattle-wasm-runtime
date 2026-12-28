-- SPDX-License-Identifier: Apache-2.0
import Command
import Dispatch

namespace Wrapper
open Command Dispatch

-- wasm::command, including the unreachable cleanup between the last
-- conditional jump and the epilogue. PCs are relative to its entry.
def invokeOffset : Nat := 384
def code : List Nat :=
  [0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x48, 0x81, 0xec, 0x88, 0x00, 0x00,
   0x00, 0x4c, 0x39, 0xfc, 0x0f, 0x8c, 0xca, 0xf1, 0x01, 0x00, 0x4c, 0x8b,
   0x94, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x9c, 0x24, 0xb8, 0x00,
   0x00, 0x00, 0x48, 0x8b, 0xac, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x4c, 0x8b,
   0xa4, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x4c, 0x89, 0x14, 0x24, 0x48, 0x89,
   0x5c, 0x24, 0x08, 0x48, 0x89, 0x6c, 0x24, 0x10, 0x4c, 0x89, 0x64, 0x24,
   0x18, 0xe8, 0x32, 0x01, 0x00, 0x00, 0x48, 0x89, 0x4c, 0x24, 0x30, 0x48,
   0x89, 0x74, 0x24, 0x40, 0x4c, 0x8b, 0xd0, 0x4c, 0x89, 0x54, 0x24, 0x50,
   0x48, 0x89, 0x54, 0x24, 0x58, 0x4c, 0x8b, 0x5c, 0x24, 0x30, 0x4c, 0x89,
   0x5c, 0x24, 0x60, 0x4c, 0x8b, 0x5c, 0x24, 0x40, 0x4c, 0x89, 0x5c, 0x24,
   0x68, 0x48, 0x89, 0x7c, 0x24, 0x70, 0x4c, 0x89, 0x44, 0x24, 0x78, 0xbf,
   0x01, 0x00, 0x00, 0x00, 0x49, 0x83, 0xfa, 0x02, 0x75, 0x34, 0x80, 0xfa,
   0x02, 0x75, 0x0e, 0x41, 0xb8, 0x02, 0x00, 0x00, 0x00, 0x41, 0xb9, 0x01,
   0x00, 0x00, 0x00, 0xeb, 0x4f, 0x80, 0xfa, 0x01, 0x75, 0x0e, 0x41, 0xb8,
   0x02, 0x00, 0x00, 0x00, 0x41, 0xb9, 0x03, 0x00, 0x00, 0x00, 0xeb, 0x3c,
   0x41, 0xb8, 0x02, 0x00, 0x00, 0x00, 0x41, 0xb9, 0x04, 0x00, 0x00, 0x00,
   0xeb, 0x2e, 0x33, 0xff, 0x4c, 0x8b, 0x64, 0x24, 0x70, 0x48, 0x8b, 0x6c,
   0x24, 0x78, 0x41, 0x83, 0xfa, 0x01, 0xbe, 0x00, 0x00, 0x00, 0x00, 0x48,
   0x0f, 0x44, 0x74, 0x24, 0x40, 0x4d, 0x8b, 0xc2, 0x4c, 0x8b, 0xca, 0x48,
   0x8b, 0x4c, 0x24, 0x30, 0x4c, 0x8b, 0x6c, 0x24, 0x40, 0x48, 0x8b, 0xde,
   0x85, 0xff, 0x74, 0x66, 0x48, 0x8b, 0x54, 0x24, 0x50, 0x48, 0x83, 0xfa,
   0x02, 0x74, 0x5b, 0x48, 0x8b, 0x54, 0x24, 0x50, 0x85, 0xd2, 0x75, 0x2a,
   0x4c, 0x89, 0x44, 0x24, 0x20, 0x4c, 0x89, 0x4c, 0x24, 0x28, 0x48, 0x89,
   0x4c, 0x24, 0x38, 0x48, 0x8d, 0x7c, 0x24, 0x58, 0xe8, 0xef, 0xe9, 0xfe,
   0xff, 0x4c, 0x8b, 0x44, 0x24, 0x20, 0x4c, 0x8b, 0x4c, 0x24, 0x28, 0x48,
   0x8b, 0x4c, 0x24, 0x38, 0xeb, 0x28, 0x4c, 0x89, 0x44, 0x24, 0x20, 0x4c,
   0x89, 0x4c, 0x24, 0x28, 0x48, 0x89, 0x4c, 0x24, 0x38, 0x48, 0x8d, 0x7c,
   0x24, 0x58, 0xe8, 0x35, 0xab, 0xfe, 0xff, 0x4c, 0x8b, 0x44, 0x24, 0x20,
   0x4c, 0x8b, 0x4c, 0x24, 0x28, 0x48, 0x8b, 0x4c, 0x24, 0x38, 0x49, 0x8b,
   0xc0, 0x49, 0x8b, 0xd1, 0x49, 0x8b, 0xf5, 0x49, 0x8b, 0xfc, 0x4c, 0x8b,
   0xc5, 0x4c, 0x8b, 0xcb, 0x48, 0x81, 0xc4, 0x88, 0x00, 0x00, 0x00, 0x41,
   0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3]

-- Only the stack-relative loads and stores in these exact blocks
-- are supported. Decode branch offsets and immediate status words
-- independently of the constructors in the command contract.
private inductive Block where
  | enter (target next : Nat)
  | spill (tag equal other : Nat)
  | testDL (byte equal other : Nat)
  | status (r8 r9 next : Nat)
  | success (tag next : Nat)
  | testEDI (ifZero other : Nat)
  | reload (tag equal other : Nat)
  | leave
  deriving DecidableEq

private def forward (next disp : Nat) (k : Nat → Block) :=
  if disp < 128 then some (k (next + disp)) else none

private def prologue := [
  0x53, 0x55, 0x41, 0x54, 0x41, 0x55,       -- push rbx,rbp,r12,r13
  0x48, 0x81, 0xec, 136, 0, 0, 0,           -- sub rsp,136
  0x4c, 0x39, 0xfc, 0x0f, 0x8c, 0xca, 0xf1, 1, 0, -- cmp rsp,r15; jl overflow
  0x4c, 0x8b, 0x94, 0x24, 176, 0, 0, 0,     -- r10,rbx,rbp,r12 <- incoming words
  0x48, 0x8b, 0x9c, 0x24, 184, 0, 0, 0,
  0x48, 0x8b, 0xac, 0x24, 192, 0, 0, 0,
  0x4c, 0x8b, 0xa4, 0x24, 200, 0, 0, 0,
  0x4c, 0x89, 0x14, 0x24,                   -- outgoing words <- same four
  0x48, 0x89, 0x5c, 0x24, 8,
  0x48, 0x89, 0x6c, 0x24, 16,
  0x4c, 0x89, 0x64, 0x24, 24]

private def stores := [
  0x48, 0x89, 0x4c, 0x24, 48,               -- save rcx,rsi
  0x48, 0x89, 0x74, 0x24, 64,
  0x4c, 0x8b, 0xd0,                         -- mov r10,rax
  0x4c, 0x89, 0x54, 0x24, 80,               -- save r10,rdx
  0x48, 0x89, 0x54, 0x24, 88,
  0x4c, 0x8b, 0x5c, 0x24, 48,               -- copy saved rcx,rsi via r11
  0x4c, 0x89, 0x5c, 0x24, 96,
  0x4c, 0x8b, 0x5c, 0x24, 64,
  0x4c, 0x89, 0x5c, 0x24, 104,
  0x48, 0x89, 0x7c, 0x24, 112,              -- save rdi,r8
  0x4c, 0x89, 0x44, 0x24, 120,
  0xbf, 1, 0, 0, 0]                         -- mov edi,1

private def fetch (bs : List Nat) (pc : Nat) : Option Block :=
  let rest := bs.drop pc
  if rest.take prologue.length == prologue then
    match rest.drop prologue.length with
    | 0xe8 :: a :: b :: c :: d :: _ =>
      let next := pc + prologue.length + 5
      let off := a + 256 * (b + 256 * (c + 256 * d))
      if d < 128 then some (.enter (next + off) next) else none
    | _ => none
  else if rest.take stores.length == stores then
    match rest.drop stores.length with
    | 0x49 :: 0x83 :: 0xfa :: t :: 0x75 :: d :: _ => -- cmp r10,imm8; jne
      let next := pc + stores.length + 6
      if t < 128 then forward next d (.spill t next) else none
    | _ => none
  else match rest with
  | 0x80 :: 0xfa :: n :: 0x75 :: d :: _ => forward (pc + 5) d (.testDL n (pc + 5))
  -- mov r8d,imm32; mov r9d,imm32; jmp
  | 0x41 :: 0xb8 :: a :: 0 :: 0 :: 0 :: 0x41 :: 0xb9 :: b :: 0 :: 0 :: 0 :: 0xeb :: d :: _ =>
    forward (pc + 14) d (.status a b)
  -- xor edi,edi; reload r12,rbp; cmp r10d,imm8; mov esi,0; cmove rsi,[rsp+64]
  -- mov r8,r10; mov r9,rdx; reload rcx,r13; mov rbx,rsi
  | 0x33 :: 0xff :: 0x4c :: 0x8b :: 0x64 :: 0x24 :: 112 :: 0x48 :: 0x8b :: 0x6c :: 0x24 :: 120 ::
    0x41 :: 0x83 :: 0xfa :: t :: 0xbe :: 0 :: 0 :: 0 :: 0 :: 0x48 :: 0x0f :: 0x44 :: 0x74 :: 0x24 :: 64 ::
    0x4d :: 0x8b :: 0xc2 :: 0x4c :: 0x8b :: 0xca :: 0x48 :: 0x8b :: 0x4c :: 0x24 :: 48 ::
    0x4c :: 0x8b :: 0x6c :: 0x24 :: 64 :: 0x48 :: 0x8b :: 0xde :: _ =>
      if t < 128 then some (.success t (pc + 46)) else none
  | 0x85 :: 0xff :: 0x74 :: d :: _ =>
      forward (pc + 4) d (fun dest => .testEDI dest (pc + 4))
  -- mov rdx,[rsp+80]; cmp rdx,imm8; je
  | 0x48 :: 0x8b :: 0x54 :: 0x24 :: 80 :: 0x48 :: 0x83 :: 0xfa :: t :: 0x74 :: d :: _ =>
      if t < 128 then forward (pc + 11) d (fun dest => .reload t dest (pc + 11)) else none
  -- rax,rdx,rsi,rdi,r8,r9 <- r8,r9,r13,r12,rbp,rbx
  -- add rsp,136; pop r13,r12,rbp,rbx; ret
  | 0x49 :: 0x8b :: 0xc0 :: 0x49 :: 0x8b :: 0xd1 :: 0x49 :: 0x8b :: 0xf5 ::
    0x49 :: 0x8b :: 0xfc :: 0x4c :: 0x8b :: 0xc5 :: 0x4c :: 0x8b :: 0xcb ::
    0x48 :: 0x81 :: 0xc4 :: 136 :: 0 :: 0 :: 0 :: 0x41 :: 0x5d :: 0x41 :: 0x5c :: 0x5d :: 0x5b :: 0xc3 :: _ =>
      some .leave
  | _ => none

set_option maxRecDepth 4096
private theorem entry : fetch code 0 = some (.enter invokeOffset 78) := by decide
private theorem spill : fetch code 78 = some (.spill 2 142 194) := by decide
private theorem first : fetch code 142 = some (.testDL 2 147 161) := by decide
private theorem second : fetch code 161 = some (.testDL 1 166 180) := by decide
private theorem one : fetch code 147 = some (.status 2 1 240) := by decide
private theorem three : fetch code 166 = some (.status 2 3 240) := by decide
private theorem four : fetch code 180 = some (.status 2 4 240) := by decide
private theorem success : fetch code 194 = some (.success 1 240) := by decide
private theorem test : fetch code 240 = some (.testEDI 346 244) := by decide
private theorem reload : fetch code 244 = some (.reload 2 346 255) := by decide
private theorem leave : fetch code 346 = some .leave := by decide

abbrev Registers := Nat × Nat × Nat × Nat × Nat × Nat
abbrev Slots := Nat × Nat × Nat × Nat
abbrev Arguments := Registers × Slots

structure Saved where
  rbx : Nat
  rbp : Nat
  r12 : Nat
  r13 : Nat

structure Regs where
  rax : Nat
  rdx : Nat
  rcx : Nat
  rsi : Nat
  rdi : Nat
  r8 : Nat
  r9 : Nat

structure Returned where
  regs : Regs
  scratch : Saved

structure Exit where
  regs : Regs
  saved : Saved
  pc : Nat
  stack : Stack

-- RSP just before calling command, with the four argument slots
-- followed by any other live words of its caller.
def before (rsp : Nat) (args : Arguments) (tail : List Nat) : Stack :=
  let (a,b,c,d) := args.2
  ⟨rsp, a :: b :: c :: d :: tail⟩

private def push (s : Stack) (ret : Nat) (v : Saved) : Stack :=
  ⟨s.rsp - 176, (List.replicate 17 0 ++ v.r13 :: v.r12 :: v.rbp :: v.rbx :: ret :: s.words)⟩

private def setup (s : Stack) (resumePC : Nat) : Option Stack := do
  let a :: b :: c :: d :: _ := s.words.drop 22 | none
  -- CALL pushes the return address below the four stores. Unused
  -- reserved slots are placeholders, never loaded before a store.
  pure ⟨s.rsp - 8, resumePC :: a :: b :: c :: d :: s.words.drop 4⟩

private def pop (s : Stack) (regs : Regs) : Option Exit := do
  let r13 :: r12 :: rbp :: rbx :: pc :: tail := s.words.drop 17 | none
  pure ⟨regs, ⟨rbx,rbp,r12,r13⟩, pc, ⟨s.rsp + 176, tail⟩⟩

private def saveReport (s : Stack) (r : Regs) : Option Stack := do
  let words := (s.words.set 6 r.rcx).set 8 r.rsi
  let words := (words.set 10 r.rax).set 11 r.rdx
  let x ← words[6]?
  let y ← words[8]?
  let words := (words.set 12 x).set 13 y
  pure ⟨s.rsp, (words.set 14 r.rdi).set 15 r.r8⟩

-- No semantics for the two destructor calls. A path through either
-- fails to reach a decoded leave block.
private def finish (bs : List Nat) (pc edi : Nat) (s : Stack) (r8 r9 rcx : Nat)
    (v : Saved) : Option Exit := do
  let some (.testEDI dest more) := fetch bs pc | none
  let mut resumePC := dest
  if edi % 2^32 ≠ 0 then
    let some (.reload tag equal other) := fetch bs more | none
    let rdx ← s.words[10]?
    resumePC := if rdx = tag then equal else other
  let some .leave := fetch bs resumePC | none
  pop s ⟨r8,r9,rcx,v.r13,v.r12,v.rbp,v.rbx⟩

private def errorPC (bs : List Nat) (pc dl : Nat) : Option Nat := do
  let some (.testDL firstByte firstPC next) := fetch bs pc | none
  if dl = firstByte then return firstPC
  let some (.testDL secondByte secondPC lastPC) := fetch bs next | none
  pure (if dl = secondByte then secondPC else lastPC)

private def resume (bs : List Nat) (pc : Nat) (frame : Stack) (out : Returned) : Option Exit := do
  let some (.spill tag equal other) := fetch bs pc | none
  let r := out.regs
  let s ← saveReport frame r
  let r10 := r.rax
  if r10 = tag then
    let branch ← errorPC bs equal (r.rdx % 256)
    let some (.status r8 r9 next) := fetch bs branch | none
    finish bs next 1 s r8 r9 r.rcx out.scratch
  else
    let some (.success imm next) := fetch bs other | none
    let r12 ← s.words[14]?
    let rbp ← s.words[15]?
    let len ← s.words[8]?
    let rsi := if r10 % 2^32 = imm then len else 0
    let rcx ← s.words[6]?
    let r13 ← s.words[8]?
    finish bs next 0 s r10 r.rdx rcx ⟨rsi,rbp,r12,r13⟩

-- The callee is abstract. It returns to the pushed PC and respects
-- the caller's stack. Its non-result registers may be arbitrary.
def run (bs : List Nat) (invoke : Arguments → Option Returned)
    (limit ret : Nat) (s : Stack) (v : Saved) (regs : Registers) : Option Exit := do
  let some (.enter target pc) := fetch bs 0 | none
  let frame := push s ret v
  guard (s.rsp < 2^63 ∧ limit ≤ frame.rsp ∧ target = invokeOffset)
  let call ← setup frame pc
  let next :: a :: b :: c :: d :: _ := call.words | none
  let result ← invoke (regs, a, b, c, d)
  resume bs next ⟨call.rsp + 8, call.words.drop 1⟩ result

def callFrame (s : Stack) (ret : Nat) (v : Saved) (slots : Slots) : Stack :=
  let (a,b,c,d) := slots
  ⟨s.rsp - 176, a :: b :: c :: d :: (List.replicate 13 0 ++
    v.r13 :: v.r12 :: v.rbp :: v.rbx :: ret :: s.words)⟩

private theorem forwarded (invoke : Arguments → Option Returned) (args : Arguments)
    (limit ret rsp : Nat) (tail : List Nat) (v : Saved) (user : rsp < 2^63) (space : limit + 184 ≤ rsp) :
    let s := before rsp args tail
    run code invoke limit ret s v args.1 =
      (invoke args).bind (resume code 78 (callFrame s ret v args.2)) := by
  rcases args with ⟨regs,a,b,c,d⟩
  have guardOK : limit ≤ rsp - 176 := by omega
  have reset : rsp - 176 - 8 + 8 = rsp - 176 := by omega
  simp only [run, entry, before, push, guard, user, guardOK, and_self, and_true, if_true, pure_bind]
  simp [setup, callFrame, reset, List.replicate_succ]

-- A heap view interprets the two opaque descriptor words and length.
-- The wrapper has no loads or stores through the returned descriptor.
abbrev Heap := (width : Nat) → Nat → Nat → (len : Nat) →
  Option { xs : List (BitVec width) // xs.length = len }

def reportAt (heap : Heap) (r : Regs) : Report → Prop
  | .Err fault => r.rax = 2 ∧ r.rdx % 256 = match fault with
    | .Unsupported => 2
    | .Trap => 1
    | .Exhausted => 0
  | .Ok (.Numbers values, steps, pages) =>
    r.rax = 0 ∧ r.rdi = steps ∧ r.r8 = pages ∧
    ∃ xs, heap 64 r.rdx r.rcx r.rsi = some xs ∧ xs.val.map BitVec.toNat = values
  | .Ok (.Written bytes, steps, pages) =>
    r.rax = 1 ∧ r.rdi = steps ∧ r.r8 = pages ∧
    ∃ xs, heap 8 r.rdx r.rcx r.rsi = some xs ∧ xs.val.map BitVec.toNat = bytes

def readReply (heap : Heap) (r : Regs) : Option Reply := do
  match r.rax with
  | 0 =>
    let xs ← heap 64 r.rdx r.rcx r.rsi
    pure (.Ok (.Numbers (xs.val.map BitVec.toNat), r.rdi, r.r8, r.r9))
  | 1 =>
    let xs ← heap 8 r.rdx r.rcx r.rsi
    pure (.Ok (.Written (xs.val.map BitVec.toNat), r.rdi, r.r8, r.r9))
  | 2 => pure (.Err (r.rdx % 256))
  | _ => none

private theorem resumed (heap : Heap) (s : Stack) (ret : Nat) (v : Saved) (slots : Slots)
    (out : Returned) (report : Report) (ok : reportAt heap out.regs report)
    (room : 176 ≤ s.rsp) :
    ∃ regs, resume code 78 (callFrame s ret v slots) out = some ⟨regs,v,ret,s⟩ ∧
      readReply heap regs = some (command report) := by
  rcases slots with ⟨a,b,c,d⟩
  rcases report with ⟨⟨(_|_),steps,pages⟩⟩ | ⟨(_|_|_)⟩
  all_goals simp only [reportAt] at ok
  all_goals first
    | obtain ⟨tag, rfl, rfl, xs, data, rfl⟩ := ok
    | obtain ⟨tag, low⟩ := ok
  all_goals
    simp [resume, spill, tag, callFrame, saveReport, List.replicate_succ, List.set,
      errorPC, first, second, *, one, three, four, success, finish, test, reload, leave,
      pop, Nat.sub_add_cancel room, readReply, command]
  exact xs.property.symm

-- RSP and R15 are in the nonnegative signed range. The 184 bytes
-- cover both return addresses, the four pushes and the reserved area.
-- The callee is responsible for any additional space it needs.
theorem result (invoke : Arguments → Option Returned) (args : Arguments)
    (limit ret rsp : Nat) (tail : List Nat) (v : Saved) (heap : Heap)
    (out : Returned) (report : Report) (user : rsp < 2^63)
    (space : limit + 184 ≤ rsp) (called : invoke args = some out)
    (valid : reportAt heap out.regs report) :
    let s := before rsp args tail
    ∃ regs, run code invoke limit ret s v args.1 = some ⟨regs,v,ret,s⟩ ∧
      ∀ reply, readReply heap regs = some reply ↔ recover reply = some report := by
  have room : 176 ≤ (before rsp args tail).rsp := by simp [before]; omega
  obtain ⟨regs, exit, decoded⟩ := resumed heap _ ret v args.2 out report valid room
  refine ⟨regs, ?_, ?_⟩
  · rw [forwarded invoke args limit ret rsp tail v user space, called]; exact exit
  · intro reply
    rw [decoded, Option.some.injEq, exact_result]

def boundedRegs (r : Regs) :=
  r.rax < 2^64 ∧ r.rdx < 2^64 ∧ r.rcx < 2^64 ∧ r.rsi < 2^64 ∧
  r.rdi < 2^64 ∧ r.r8 < 2^64 ∧ r.r9 < 2^64

-- An abstract view containing one vector at a given descriptor.
-- This does not allocate memory or assume a physical pointer layout.
private def buffer {w : Nat} (xs : List (BitVec w)) (a b : Nat) : Heap :=
  fun width x y len =>
    if x = a ∧ y = b then
      if h : w = width then
        if n : xs.length = len then some ⟨h ▸ xs, by subst width; exact n⟩
        else none
      else none
    else none

-- Exact feasibility of the report representation. The two opaque
-- descriptor fields are arbitrary machine words on success.
theorem representable (report : Report) (a b : BitVec 64) :
    ReportFits report ↔ ∃ r heap, boundedRegs r ∧ reportAt heap r report ∧
      (∀ value, report = .Ok value → r.rdx = a.toNat ∧ r.rcx = b.toNat) := by
  rcases report with ⟨⟨(_|_),steps,pages⟩⟩ | ⟨fault⟩
  · rename_i values
    constructor
    · rintro ⟨words, len, fuel, size⟩
      obtain ⟨xs, eq⟩ := (Command.bounded 64 values).mp words
      subst values
      refine ⟨⟨0,a.toNat,b.toNat,xs.length,steps,pages,0⟩, buffer xs a.toNat b.toNat,
        ⟨by simp,a.isLt,b.isLt,by simpa using len,fuel,size,by simp⟩, ?_, by simp⟩
      exact ⟨rfl,rfl,rfl,⟨xs,rfl⟩,by simp [buffer],rfl⟩
    · rintro ⟨r,heap,⟨_,_,_,len,fuel,size,_⟩,⟨_,rfl,rfl,xs,_,rfl⟩,_⟩
      exact ⟨(Command.bounded 64 _).mpr ⟨xs.val,rfl⟩,by simpa [xs.property] using len,fuel,size⟩
  · rename_i bytes
    constructor
    · rintro ⟨octets, len, fuel, size⟩
      obtain ⟨xs, eq⟩ := (Command.bounded 8 bytes).mp octets
      subst bytes
      refine ⟨⟨1,a.toNat,b.toNat,xs.length,steps,pages,0⟩, buffer xs a.toNat b.toNat,
        ⟨by simp,a.isLt,b.isLt,by simpa using len,fuel,size,by simp⟩, ?_, by simp⟩
      exact ⟨rfl,rfl,rfl,⟨xs,rfl⟩,by simp [buffer],rfl⟩
    · rintro ⟨r,heap,⟨_,_,_,len,fuel,size,_⟩,⟨_,rfl,rfl,xs,_,rfl⟩,_⟩
      exact ⟨(Command.bounded 8 _).mpr ⟨xs.val,rfl⟩,by simpa [xs.property] using len,fuel,size⟩
  · constructor
    · intro _
      let dl := match fault with
        | .Unsupported => 2
        | .Trap => 1
        | .Exhausted => 0
      refine ⟨⟨2,dl,0,0,0,0,0⟩, fun _ _ _ _ => none, ?_, ?_, by simp⟩
      · cases fault <;> simp [dl,boundedRegs]
      · cases fault <;> simp [dl,reportAt]
    · intro _
      exact True.intro

end Wrapper
