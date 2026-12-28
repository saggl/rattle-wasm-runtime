-- SPDX-License-Identifier: Apache-2.0
import Wrapper
import Lookup
namespace Invoke
open Command Command.Result Command.Provider Command.Fault List

inductive Expect where
  | Success
  | StartTrap
  | LinkFailure
open Expect

abbrev Fuel := Option Nat × Nat
abbrev World (I S : Type) := List I × S × Fuel

-- The caller decides which helper to call and passes the current world
-- and budget. The helpers' own behavior is a parameter of this proof.
structure Calls (I S : Type) where
  empty_store : Nat → S
  keyOf : I → List Nat
  instantiate : World I S → List Nat → List Nat → Expect → Result (World I S) Fault
  input_provider : World I S → List Nat → List Nat → Result (World I S) Fault
  output_provider : World I S → List Nat → Nat → Result (World I S) Fault
  requests : List I → Nat → Bool → S → Fuel → Nat → List Nat → List Request → Report

variable {I S : Type} (c : Calls I S)

-- Begin AnTT equations
def load_providers : World I S → Providers → Result (World I S) Fault
  | world, [] => Ok world
  | world, item :: rest =>
    let loaded : Result (World I S) Fault := match item.2 with
      | WasmModule bytes => c.instantiate world item.1 bytes Success
      | Bytes bytes => c.input_provider world item.1 bytes
      | Sink limit => c.output_provider world item.1 limit
    match (Lookup.provider c.keyOf world.1 item.1 world.1) with
      | some _ => Err Unsupported
      | none => match loaded with
          | Err fault => Err fault
          | Ok next => load_providers next rest

def invoke (providers : Providers) (input : List Nat) (expect : Expect)
    (items : List Request) (budget : Option Nat) (pages : Nat) : Report :=
    match (load_providers c ([], c.empty_store pages, (budget, 0)) providers) with
      | Err fault => Err fault
      | Ok world =>
          let id := length world.1
          match (c.instantiate world [] input expect) with
            | Err fault => Err fault
            | Ok (instances, store, budget) => c.requests instances id (match expect with | Success => false | _ => true) store budget pages [] items
-- End AnTT equations

-- Keep failure sites distinct even when they return the same fault.
inductive Origin where
  | duplicate
  | providerFailed (fault : Fault)
  | mainFailed (fault : Fault)
  | requested (report : Report)

def Origin.report : Origin → Report
  | .duplicate => Err Unsupported
  | .providerFailed fault | .mainFailed fault => Err fault
  | .requested r => r

def providers (done : World I S → Origin) (world : World I S) : Providers → Origin
  | [] => done world
  | (key, source) :: rest =>
    match world.1.findIdx? (fun m => Lookup.text_eq (c.keyOf m) key) with
    | some _ => .duplicate
    | none =>
      let loaded := match source with
        | WasmModule bytes => c.instantiate world key bytes Success
        | Bytes bytes => c.input_provider world key bytes
        | Sink limit => c.output_provider world key limit
      match loaded with
      | Err fault => .providerFailed fault
      | Ok next => providers done next rest

private theorem providers_report (done : World I S → Origin) (world : World I S) (xs : Providers) :
    (providers c done world xs).report = match load_providers c world xs with
      | Err fault => Err fault
      | Ok next => (done next).report := by
  induction xs generalizing world with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨key, source⟩ := item
    simp only [providers, load_providers, Lookup.first]
    cases world.1.findIdx? (fun m => Lookup.text_eq (c.keyOf m) key) with
    | some _ => rfl
    | none =>
      cases source <;> simp only
      all_goals split <;> first | rfl | apply ih

def route (xs : Providers) (input : List Nat) (expect : Expect)
    (items : List Request) (budget : Option Nat) (pages : Nat) :=
  let finish := fun world : World I S =>
    match c.instantiate world [] input expect with
    | Err fault => Origin.mainFailed fault
    | Ok (instances, store, remaining) =>
      let failed := match expect with | Success => false | _ => true
      .requested (c.requests instances world.1.length failed store remaining pages [] items)
  providers c finish ([], c.empty_store pages, (budget, 0)) xs

theorem report (xs : Providers) (input : List Nat) (expect : Expect)
    (items : List Request) (budget : Option Nat) (pages : Nat) :
    (route c xs input expect items budget pages).report = invoke c xs input expect items budget pages := by
  unfold route invoke
  rw [providers_report]
  split
  · rfl
  · split <;> rfl

-- The four return blocks of wasm::execute::invoke. Offsets are relative
-- to the symbol. The success branches of the two tag tests continue
-- elsewhere in the function and are not exits.

def duplicateOffset : Nat := 542
def duplicateCode : List Nat :=
  [0xb8, 0x02, 0x00, 0x00, 0x00, 0xba, 0x02, 0x00, 0x00, 0x00, 0x48, 0x81,
   0xc4, 0x38, 0x01, 0x00, 0x00, 0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3]

def providerOffset : Nat := 1291
def providerCode : List Nat :=
  [0x48, 0x83, 0xbc, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x02, 0x75, 0x1b, 0xb8,
   0x02, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x94, 0x24, 0x98, 0x00, 0x00, 0x00,
   0x48, 0x81, 0xc4, 0x38, 0x01, 0x00, 0x00, 0x41, 0x5d, 0x41, 0x5c, 0x5d,
   0x5b, 0xc3]

def mainOffset : Nat := 1622
def mainCode : List Nat :=
  [0x4d, 0x8b, 0xd1, 0x4d, 0x8b, 0xc8, 0x4c, 0x8b, 0xc6, 0x48, 0x8b, 0xf1,
   0x48, 0x8b, 0xca, 0x48, 0x8b, 0xd0, 0x48, 0x83, 0xff, 0x02, 0x75, 0x13,
   0xb8, 0x02, 0x00, 0x00, 0x00, 0x48, 0x81, 0xc4, 0x38, 0x01, 0x00, 0x00,
   0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3]

def requestsOffset : Nat := 1775
def requestsCode : List Nat :=
  [0xe8, 0x7c, 0x5d, 0x01, 0x00, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x00, 0x00,
   0x00, 0x48, 0x89, 0x54, 0x24, 0x18, 0x4c, 0x8b, 0xe9, 0x4c, 0x8b, 0xe6,
   0x48, 0x8b, 0xef, 0x49, 0x8b, 0xd8, 0x48, 0x8d, 0xbc, 0x24, 0xf8, 0x00,
   0x00, 0x00, 0xe8, 0xd6, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0,
   0x00, 0x00, 0x00, 0x48, 0x8b, 0x54, 0x24, 0x18, 0x49, 0x8b, 0xcd, 0x49,
   0x8b, 0xf4, 0x48, 0x8b, 0xfd, 0x4c, 0x8b, 0xc3, 0x48, 0x81, 0xc4, 0x38,
   0x01, 0x00, 0x00, 0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3]

def batchOffset : Nat := 91248
def dropOffset : Nat := 2032

private inductive Block where
  | duplicate (tag fault : Nat)
  | provider (test tag : Nat)
  | main (test tag : Nat)
  | requests (batch cleanup : Nat)
  deriving DecidableEq

-- ADD RSP,312; POP R13,R12,RBP,RBX; RET.
private def leave := [0x48, 0x81, 0xc4, 0x38, 1, 0, 0, 0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3]

private def forward (next a b c d : Nat) : Option Nat := do
  guard (d < 128)
  return next + a + 256 * (b + 256 * (c + 256 * d))

private def decode (bs : List Nat) : Option Block := do
  match bs with
  -- MOV EAX,tag and MOV EDX,fault after cleanup.
  | 0xb8 :: tag :: 0 :: 0 :: 0 :: 0xba :: fault :: 0 :: 0 :: 0 :: rest =>
    guard (rest = leave)
    return .duplicate tag fault
  -- CMP [RSP+160],test; JNE past RET; MOV EAX,tag; MOV RDX,[RSP+152].
  | 0x48 :: 0x83 :: 0xbc :: 0x24 :: 160 :: 0 :: 0 :: 0 :: test :: 0x75 :: d ::
    0xb8 :: tag :: 0 :: 0 :: 0 :: 0x48 :: 0x8b :: 0x94 :: 0x24 :: 152 :: 0 :: 0 :: 0 :: rest =>
    guard (test < 128 ∧ d < 128 ∧ 11+d = bs.length ∧ rest = leave)
    return .provider test tag
  -- Shuffle the world result into RDX,RCX,RSI,R8,R9,R10, retaining
  -- RDI as the discriminant. JNE skips the failure return.
  | 0x4d :: 0x8b :: 0xd1 :: 0x4d :: 0x8b :: 0xc8 :: 0x4c :: 0x8b :: 0xc6 ::
    0x48 :: 0x8b :: 0xf1 :: 0x48 :: 0x8b :: 0xca :: 0x48 :: 0x8b :: 0xd0 ::
    0x48 :: 0x83 :: 0xff :: test :: 0x75 :: d :: 0xb8 :: tag :: 0 :: 0 :: 0 :: rest =>
    guard (test < 128 ∧ d < 128 ∧ 24+d = bs.length ∧ rest = leave)
    return .main test tag
  -- CALL requests. Spill RAX,RDX at +176,+24 and move RCX,RSI,RDI,R8
  -- to R13,R12,RBP,RBX. Drop the instance vector at RSP+248, then reload.
  | 0xe8 :: a :: b :: c :: d :: rest =>
    let batch ← forward (requestsOffset+5) a b c d
    guard (rest.take 33 = [0x48, 0x89, 0x84, 0x24, 176, 0, 0, 0, 0x48, 0x89, 0x54, 0x24, 24,
      0x4c, 0x8b, 0xe9, 0x4c, 0x8b, 0xe6, 0x48, 0x8b, 0xef, 0x49, 0x8b, 0xd8,
      0x48, 0x8d, 0xbc, 0x24, 248, 0, 0, 0])
    let 0xe8 :: a :: b :: c :: d :: tail := rest.drop 33 | none
    let cleanup ← forward (requestsOffset+43) a b c d
    guard (tail = [0x48, 0x8b, 0x84, 0x24, 176, 0, 0, 0, 0x48, 0x8b, 0x54, 0x24, 24,
      0x49, 0x8b, 0xcd, 0x49, 0x8b, 0xf4, 0x48, 0x8b, 0xfd, 0x4c, 0x8b, 0xc3] ++ leave)
    return .requests batch cleanup
  | _ => none

set_option maxRecDepth 4096
private theorem duplicate : decode duplicateCode = some (.duplicate 2 2) := by decide
private theorem provider : decode providerCode = some (.provider 2 2) := by decide
private theorem main : decode mainCode = some (.main 2 2) := by decide
private theorem requests : decode requestsCode = some (.requests batchOffset dropOffset) := by decide

open Wrapper
-- At the last call, requests produces a report and the vector destructor
-- may clobber any volatile register. Neither may overwrite a live spill
-- or change the result vector. Only the last R9 survives the reloads.
structure State where
  pc : Nat
  regs : Regs
  stack : Dispatch.Stack
  batch : Regs
  afterDrop : Regs

private def pop (s : Dispatch.Stack) (r : Regs) : Option Exit := do
  let r13 :: r12 :: rbp :: rbx :: pc :: tail := s.words.drop 39 | none
  return ⟨r, ⟨rbx,rbp,r12,r13⟩, pc, ⟨s.rsp + 352, tail⟩⟩

private def restore (s : Dispatch.Stack) (r : Regs) (last : Regs) : Option Exit := do
  let slots := (s.words.set 22 r.rax).set 3 r.rdx
  let keep : Saved := ⟨r.r8,r.rdi,r.rsi,r.rcx⟩
  let a ← slots[22]?
  let b ← slots[3]?
  pop ⟨s.rsp,slots⟩ ⟨a,b,keep.r13,keep.r12,keep.rbp,keep.rbx,last.r9⟩

def run (s : State) : Option Exit := do
  let r := s.regs
  if s.pc = duplicateOffset then
    let some (.duplicate tag fault) := decode duplicateCode | none
    pop s.stack { r with rax := tag, rdx := fault }
  else if s.pc = providerOffset then
    let some (.provider test tag) := decode providerCode | none
    let disc ← s.stack.words[20]?
    guard (disc = test)
    let fault ← s.stack.words[19]?
    pop s.stack { r with rax := tag, rdx := fault }
  else if s.pc = mainOffset then
    let some (.main test tag) := decode mainCode | none
    guard (r.rdi = test)
    pop s.stack ⟨tag,r.rax,r.rdx,r.rcx,r.rdi,r.rsi,r.r8⟩
  else if s.pc = requestsOffset then
    let some (.requests batch cleanup) := decode requestsCode | none
    guard (batch = batchOffset ∧ cleanup = dropOffset)
    restore s.stack s.batch s.afterDrop
  else none

-- Only the low byte of a Fault is live. A failed World uses tag 2
-- in the fuel discriminant. Its payload is in the first result word.
def faultByte : Fault → Nat
  | Exhausted => 0
  | Trap => 1
  | Unsupported => 2

def reaches (heap : Heap) (s : State) : Origin → Prop
  | .duplicate => s.pc = duplicateOffset
  | .providerFailed f => s.pc = providerOffset ∧ s.stack.words[20]? = some 2 ∧
      ∃ x, s.stack.words[19]? = some x ∧ x % 256 = faultByte f
  | .mainFailed f => s.pc = mainOffset ∧ s.regs.rdi = 2 ∧ s.regs.rax % 256 = faultByte f
  | .requested r => s.pc = requestsOffset ∧ reportAt heap s.batch r

-- Require the caller's live words only. No zero-initialization or
-- particular values in the other spill slots are needed.
def frame (s : State) (saved : Saved) (ret : Nat) (caller : Dispatch.Stack) :=
  s.stack.rsp + 352 = caller.rsp ∧ caller.rsp < 2^63 ∧
  s.stack.words.drop 39 = saved.r13 :: saved.r12 :: saved.rbp :: saved.rbx :: ret :: caller.words

private theorem restored (s : Dispatch.Stack) (r last : Regs) (enough : 39 ≤ s.words.length) :
    restore s r last = pop s { r with r9 := last.r9 } := by
  simp only [restore, List.getElem?_set_ne (show 3 ≠ 22 by decide),
    List.getElem?_set_self (show 22 < s.words.length by omega),
    List.getElem?_set_self (show 3 < (s.words.set 22 r.rax).length by simp; omega)]
  simp [pop, List.drop_set_of_lt _ _ (show 3 < 39 by decide),
    List.drop_set_of_lt _ _ (show 22 < 39 by decide)]

theorem returned (heap : Heap) (s : State) (origin : Origin)
    (saved : Saved) (ret : Nat) (caller : Dispatch.Stack)
    (ready : frame s saved ret caller) (atBlock : reaches heap s origin) :
    ∃ r, run s = some ⟨r,saved,ret,caller⟩ ∧ reportAt heap r origin.report := by
  obtain ⟨sp, _, stack⟩ := ready
  have room : 39 ≤ s.stack.words.length := by
    have size := congrArg List.length stack
    simp only [length_drop, length_cons] at size
    omega
  have finish (r : Regs) : pop s.stack r = some ⟨r,saved,ret,caller⟩ := by
    simp [pop, stack, sp]
  cases origin with
  | duplicate =>
    change s.pc = duplicateOffset at atBlock
    refine ⟨{s.regs with rax := 2, rdx := 2}, ?_, by exact ⟨rfl,rfl⟩⟩
    simp [run, atBlock, duplicate, finish]
  | providerFailed f =>
    obtain ⟨pc, disc, x, slot, low⟩ := atBlock
    refine ⟨{s.regs with rax := 2, rdx := x}, ?_, ?_⟩
    · simp [run, pc, duplicateOffset, providerOffset, provider, disc, slot, guard, finish]
    · cases f <;> exact ⟨rfl,low⟩
  | mainFailed f =>
    obtain ⟨pc, disc, low⟩ := atBlock
    refine ⟨⟨2,s.regs.rax,s.regs.rdx,s.regs.rcx,s.regs.rdi,s.regs.rsi,s.regs.r8⟩, ?_, ?_⟩
    · simp [run, pc, duplicateOffset, providerOffset, mainOffset, main, disc, guard, finish]
    · cases f <;> exact ⟨rfl,low⟩
  | requested r =>
    obtain ⟨pc, valid⟩ := atBlock
    refine ⟨{s.batch with r9 := s.afterDrop.r9}, ?_, ?_⟩
    · simp [run, pc, duplicateOffset, providerOffset, mainOffset, requestsOffset, requests, guard,
        restored _ _ _ room, finish]
    · rcases r with ⟨⟨(_|_),steps,pages⟩⟩ | ⟨_⟩ <;> exact valid

-- The unmodeled prefix must reach the right exit with the live fields
-- described by reaches. The compiled exit then returns to command at 78.
def complete (arrive : Wrapper.Arguments → Option State) (args : Wrapper.Arguments) :
    Option Returned := do
  let s ← arrive args
  let out ← run s
  guard (out.pc = 78)
  return ⟨out.regs,out.saved⟩

-- The registers live across invoke can differ from the original values
-- saved by command when it prepared the four stack arguments.
theorem result (xs : Providers) (input : List Nat) (expect : Expect)
    (items : List Request) (budget : Option Nat) (pages : Nat)
    (arrive : Wrapper.Arguments → Option State) (args : Wrapper.Arguments)
    (limit ret rsp : Nat) (tail : List Nat) (v live : Saved) (heap : Heap) (s : State)
    (user : rsp < 2^63) (space : limit + 528 ≤ rsp)
    (entered : arrive args = some s)
    (ready : frame s live 78 (callFrame (before rsp args tail) ret v args.2))
    (atBlock : reaches heap s (route c xs input expect items budget pages)) :
    let caller := before rsp args tail
    ∃ regs, Wrapper.run code (complete arrive) limit ret caller v args.1 =
      some ⟨regs,v,ret,caller⟩ ∧
      ∀ reply, readReply heap regs = some reply ↔
        recover reply = some (invoke c xs input expect items budget pages) := by
  obtain ⟨r, ran, valid⟩ := returned _ _ _ _ _ _ ready atBlock
  have called : complete arrive args = some ⟨r,live⟩ := by simp [complete, entered, ran, guard]
  rw [report] at valid
  exact Wrapper.result _ args limit ret rsp tail v heap _ _ user (by omega) called valid

end Invoke
