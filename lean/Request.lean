-- SPDX-License-Identifier: Apache-2.0
import Invocation

namespace Request
open Invocation
variable {I : Type} (keyOf : I → List Nat)

-- Begin AnTT equations
def request_id : List I → Nat → Bool → Option (List Nat) → Option Nat
  | _, main, trapped, none => cond trapped none (some main)
  | instances, main, _, (some name) =>
    match (Lookup.provider keyOf instances name instances) with
      | none => none
      | some i => cond (Integer.ltb i main) (some i) none
-- End AnTT equations

-- Offsets within wasm::execute::requests.
def setupOffset : Nat := 0
def setupCode : List Nat :=
  [0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x48, 0x81, 0xec, 0x98, 0x01, 0x00,
   0x00, 0x4c, 0x39, 0xfc, 0x0f, 0x8c, 0xda, 0x8b, 0x00, 0x00, 0x48, 0x89,
   0x7c, 0x24, 0x10, 0x48, 0x89, 0x74, 0x24, 0x18, 0x48, 0x89, 0x54, 0x24,
   0x20, 0x48, 0x89, 0x4c, 0x24, 0x28, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x01,
   0x00, 0x00, 0x48, 0x89, 0x44, 0x24, 0x30, 0x48, 0x8b, 0x8c, 0x24, 0xc0,
   0x01, 0x00, 0x00, 0x48, 0x8b, 0x94, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x48,
   0x8b, 0x02, 0x48, 0x89, 0x44, 0x24, 0x38, 0x48, 0x8b, 0x42, 0x08, 0x48,
   0x89, 0x44, 0x24, 0x40, 0x48, 0x8b, 0x42, 0x10, 0x48, 0x89, 0x44, 0x24,
   0x48, 0x49, 0x8b, 0xd8, 0x48, 0xc7, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00,
   0x10, 0x00, 0x00, 0x00, 0x48, 0xc7, 0x84, 0x24, 0x18, 0x01, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x48, 0xc7, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x48, 0xc7, 0x44, 0x24, 0x50, 0x01, 0x00, 0x00,
   0x00, 0x4c, 0x89, 0x4c, 0x24, 0x58, 0x48, 0x89, 0x4c, 0x24, 0x60, 0x48,
   0xc7, 0x44, 0x24, 0x68, 0x00, 0x00, 0x00, 0x00]

def headOffset : Nat := 164
def headCode : List Nat :=
  [0x48, 0x8b, 0x4c, 0x24, 0x68, 0x48, 0x3b, 0x4c, 0x24, 0x60, 0x0f, 0x83,
   0x85, 0x08, 0x00, 0x00, 0x48, 0x8d, 0x41, 0x01, 0x48, 0x89, 0x44, 0x24,
   0x68, 0x4c, 0x6b, 0xe1, 0x07, 0x48, 0x8b, 0x44, 0x24, 0x58, 0x4a, 0x8b,
   0x54, 0xe0, 0x28, 0x48, 0x85, 0xd2, 0x0f, 0x84, 0x7f, 0x01, 0x00, 0x00,
   0x48, 0x8b, 0x44, 0x24, 0x58, 0x4a, 0x8b, 0x4c, 0xe0, 0x30, 0x48, 0x8b,
   0x7c, 0x24, 0x10, 0x48, 0x8b, 0x74, 0x24, 0x18, 0xe8, 0xf3, 0xa1, 0xfe,
   0xff, 0x48, 0x8b, 0xc8, 0x48, 0x8b, 0xea, 0x83, 0xf9, 0x01, 0x0f, 0x84,
   0xa2, 0x00, 0x00, 0x00]

def indexOffset : Nat := 414
def indexCode : List Nat :=
  [0x48, 0x3b, 0x6c, 0x24, 0x20, 0x0f, 0x82, 0xa2, 0x00, 0x00, 0x00]

def selectorOffset : Nat := 587
def selectorCode : List Nat :=
  [0x4c, 0x8b, 0xed, 0xe9, 0xb3, 0x00, 0x00, 0x00, 0x40, 0x80, 0x7c, 0x24,
   0x28, 0x00, 0x0f, 0x84, 0xa2, 0x00, 0x00, 0x00]

def boundsOffset : Nat := 769
def boundsCode : List Nat :=
  [0x4c, 0x8b, 0x6c, 0x24, 0x20, 0x4c, 0x3b, 0x6c, 0x24, 0x18, 0x73, 0x0e,
   0x49, 0x6b, 0xc5, 0x1a, 0x48, 0x89, 0x44, 0x24, 0x70, 0xe9, 0xa2, 0x00,
   0x00, 0x00]

def functionOffset : Nat := 957
def functionCode : List Nat :=
  [0x48, 0x8b, 0x44, 0x24, 0x58, 0x4a, 0x8b, 0x4c, 0xe0, 0x10, 0x48, 0x85,
   0xc9, 0x0f, 0x84, 0x02, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x44, 0x24, 0x10,
   0x4c, 0x8b, 0x5c, 0x24, 0x70, 0x4a, 0x8b, 0x7c, 0xd8, 0x60, 0x48, 0x8b,
   0x44, 0x24, 0x10, 0x4c, 0x8b, 0x5c, 0x24, 0x70, 0x4a, 0x8b, 0x74, 0xd8,
   0x70, 0x48, 0x8b, 0x44, 0x24, 0x58, 0x4a, 0x8b, 0x14, 0xe0, 0x48, 0x8b,
   0x44, 0x24, 0x58, 0x4a, 0x8b, 0x4c, 0xe0, 0x08, 0x45, 0x33, 0xc0, 0xe8,
   0x77, 0x5f, 0xff, 0xff, 0x48, 0x8b, 0xc8, 0x83, 0xf9, 0x01, 0x75, 0x0c,
   0x48, 0x8b, 0xe9, 0x48, 0xc1, 0xed, 0x20, 0xe9, 0xa2, 0x00, 0x00, 0x00]

def argumentsOffset : Nat := 1280
def argumentsCode : List Nat :=
  [0x48, 0x8b, 0x44, 0x24, 0x58, 0x4e, 0x8b, 0x44, 0xe0, 0x10, 0x48, 0x8b,
   0x44, 0x24, 0x58, 0x4e, 0x8b, 0x4c, 0xe0, 0x20]

def resumeOffset : Nat := 1725
def resumeCode : List Nat :=
  [0x48, 0x8b, 0x4c, 0x24, 0x68, 0x48, 0x3b, 0x4c, 0x24, 0x60, 0x0f, 0x82,
   0xe7, 0xf9, 0xff, 0xff, 0xe9, 0x67, 0x02, 0x00, 0x00]

def globalOffset : Nat := 1746
def globalCode : List Nat :=
  [0x48, 0x8b, 0x44, 0x24, 0x10, 0x4c, 0x8b, 0x5c, 0x24, 0x70, 0x4a, 0x8b,
   0x7c, 0xd8, 0x60, 0x48, 0x8b, 0x44, 0x24, 0x10, 0x4c, 0x8b, 0x5c, 0x24,
   0x70, 0x4a, 0x8b, 0x74, 0xd8, 0x70, 0x48, 0x8b, 0x44, 0x24, 0x58, 0x4a,
   0x8b, 0x14, 0xe0, 0x48, 0x8b, 0x44, 0x24, 0x58, 0x4a, 0x8b, 0x4c, 0xe0,
   0x08, 0x41, 0xb8, 0x03, 0x00, 0x00, 0x00, 0xe8, 0x72, 0x5c, 0xff, 0xff,
   0x48, 0x8b, 0xc8, 0x83, 0xf9, 0x01, 0x75, 0x0c, 0x48, 0x8b, 0xe9, 0x48,
   0xc1, 0xed, 0x20, 0xe9, 0xa2, 0x00, 0x00, 0x00]

def againOffset : Nat := 2345
def againCode : List Nat :=
  [0x48, 0x8b, 0x4c, 0x24, 0x68, 0x48, 0x3b, 0x4c, 0x24, 0x60, 0x0f, 0x82,
   0x7b, 0xf7, 0xff, 0xff]

def lookupOffset : Int := -89376
def exportOffset : Int := -40064

open Transfer (rel)

-- The initial JAE and both back edges have identical compare operands.
-- The two branches out of the loop land at the same report block.
private def test := [0x48,0x8b,0x4c,0x24,104,0x48,0x3b,0x4c,0x24,96]
private def base := [0x48,0x8b,0x44,0x24,88]
private def loadIndex := [0x48,0x8b,0x44,0x24,16,0x4c,0x8b,0x5c,0x24,112]
private def exportArgs :=
  loadIndex ++ [0x4a,0x8b,0x7c,0xd8,96] ++ loadIndex ++ [0x4a,0x8b,0x74,0xd8,112] ++
  base ++ [0x4a,0x8b,0x14,0xe0] ++ base ++ [0x4a,0x8b,0x4c,0xe0,8]

-- Both calls test the low tag and shift the index down from the
-- upper half of the same word. Failure enters cleanup.
private def unpack (next : Nat) :=
  [0x48,0x8b,0xc8,0x83,0xf9,1,0x75,12,0x48,0x8b,0xe9,0x48,0xc1,0xed,32,0xe9] ++
  rel next (next+162)

-- Four pushes, 408 local bytes and the return address. Three
-- incoming stack words start at +448. RDX points to the fuel triple.
private def setup :=
  [0x53,0x55,0x41,0x54,0x41,0x55,0x48,0x81,0xec,152,1,0,0,0x4c,0x39,0xfc,0x0f,0x8c] ++
  rel 22 (Transfer.overflowOffset - Invoke.batchOffset) ++
  [0x48,0x89,0x7c,0x24,16,0x48,0x89,0x74,0x24,24,0x48,0x89,0x54,0x24,32,0x48,0x89,0x4c,0x24,40,
   0x48,0x8b,0x84,0x24,208,1,0,0,0x48,0x89,0x44,0x24,48,
   0x48,0x8b,0x8c,0x24,192,1,0,0,0x48,0x8b,0x94,0x24,200,1,0,0,
   0x48,0x8b,2,0x48,0x89,0x44,0x24,56,0x48,0x8b,0x42,8,0x48,0x89,0x44,0x24,64,
   0x48,0x8b,0x42,16,0x48,0x89,0x44,0x24,72,0x49,0x8b,0xd8,
   0x48,0xc7,0x84,0x24,16,1,0,0,16,0,0,0,0x48,0xc7,0x84,0x24,24,1,0,0,0,0,0,0,
   0x48,0xc7,0x84,0x24,32,1,0,0,0,0,0,0,0x48,0xc7,0x44,0x24,80,1,0,0,0,
   0x4c,0x89,0x4c,0x24,88,0x48,0x89,0x4c,0x24,96,0x48,0xc7,0x44,0x24,104,0,0,0,0]

private def checked :=
  setupOffset = 0 ∧ setupCode = setup ∧ setupCode.length = headOffset ∧ headOffset = 164 ∧
  headCode = test ++ [0x0f,0x83] ++ rel 180 2361 ++
    [0x48,0x8d,0x41,1,0x48,0x89,0x44,0x24,104,0x4c,0x6b,0xe1,7] ++
    base ++ [0x4a,0x8b,0x54,0xe0,40,0x48,0x85,0xd2,0x0f,0x84] ++ rel 212 595 ++
    base ++ [0x4a,0x8b,0x4c,0xe0,48,0x48,0x8b,0x7c,0x24,16,0x48,0x8b,0x74,0x24,24,0xe8] ++
    rel 237 lookupOffset ++ [0x48,0x8b,0xc8,0x48,0x8b,0xea,0x83,0xf9,1,0x0f,0x84] ++
    rel 252 indexOffset ∧
  indexOffset = 414 ∧ indexCode = [0x48,0x3b,0x6c,0x24,32,0x0f,0x82] ++ rel 425 selectorOffset ∧
  selectorOffset = 587 ∧ selectorCode = [0x4c,0x8b,0xed,0xe9] ++ rel 595 774 ++
    [0x40,0x80,0x7c,0x24,40,0,0x0f,0x84] ++ rel 607 boundsOffset ∧
  boundsOffset = 769 ∧ boundsCode =
    [0x4c,0x8b,0x6c,0x24,32,0x4c,0x3b,0x6c,0x24,24,0x73,14,
     0x49,0x6b,0xc5,26,0x48,0x89,0x44,0x24,112,0xe9] ++ rel 795 functionOffset ∧
  functionOffset = 957 ∧ functionCode =
    base ++ [0x4a,0x8b,0x4c,0xe0,16,0x48,0x85,0xc9,0x0f,0x84] ++ rel 976 globalOffset ++
    exportArgs ++ [0x45,0x33,0xc0,0xe8] ++ rel 1033 exportOffset ++ unpack 1053 ∧
  argumentsOffset = 1280 ∧ argumentsCode =
    base ++ [0x4e,0x8b,0x44,0xe0,16] ++ base ++ [0x4e,0x8b,0x4c,0xe0,32] ∧
  resumeOffset = 1725 ∧ resumeCode = test ++ [0x0f,0x82] ++ rel 1741 180 ++ [0xe9] ++ rel 1746 2361 ∧
  globalOffset = 1746 ∧ globalCode = exportArgs ++ [0x41,0xb8,3,0,0,0,0xe8] ++ rel 1806 exportOffset ++ unpack 1826 ∧
  againOffset = 2345 ∧ againCode = test ++ [0x0f,0x82] ++ rel 2361 180

set_option maxRecDepth 4096
private instance : Decidable checked := by unfold checked; infer_instance
private theorem matched : checked := by decide

-- Stack words at +16,+24,+32,+40 and +88,+96,+104.
structure Frame where
  instances : Nat
  size : Nat
  main : Nat
  failed : Nat
  items : Nat
  count : Nat
  index : Nat

def heap (m : Memory) : Load.Heap := ⟨some ∘ m.word,m.byte⟩

-- A rejected selector does not perform an export lookup. The outer
-- Option distinguishes a missing block or load from this rejection.
private def select (m : Memory) (f : Frame) (pos : Nat) : Option (Option Nat) := do
  let key := m.word ((pos+40) % 2^64)
  if key = 0 then return if f.failed % 256 = 0 then some f.main else none
  let length := m.word ((pos+48) % 2^64)
  let (rax,rdx) ← Lookup.run Lookup.code (heap m) f.instances f.size key length
  if rax % 2^32 ≠ 1 then return none
  let i ← rdx
  return if i < f.main then some i else none

private theorem selected (m : Memory) (f : Frame) (pos : Nat) (all : List I)
    (trapped : Bool) (target : Option (List Nat)) (room : pos+56 < 2^64)
    (size : f.size = all.length) (inside : f.instances + 208*all.length < 2^64)
    (layout : Lookup.layout keyOf (heap m) f.instances all)
    (flag : f.failed % 256 = trapped.toNat) (stored : targetAt m pos target) :
    select m f pos = some (request_id keyOf all f.main trapped target) := by
  have ptr := Nat.mod_eq_of_lt (show pos+40 < 2^64 by omega)
  cases target with
  | none =>
    change m.word (pos+40) = 0 at stored
    cases trapped <;> simp [select, ptr, stored, flag, request_id]
  | some key =>
    obtain ⟨nonzero,len,bytes⟩ := stored
    have lookup := Lookup.result keyOf (heap m) f.instances _ all key bytes inside layout
    simp only [select, ptr, Nat.mod_eq_of_lt (show pos+48 < 2^64 by omega),
      if_neg nonzero, len, size, lookup, Option.bind_eq_bind, Option.some_bind, request_id]
    cases Lookup.provider keyOf all key all with
    | none => rfl
    | some i => by_cases less : i < f.main <;> simp [Lookup.answer, Integer.ltb, less]

structure Export where
  id : Nat
  r12 : Nat
  ptr : Nat
  count : Nat
  name : Nat
  length : Nat
  kind : Nat

inductive Next where
  | finished (pc : Nat)
  | rejected (next : Nat)
  | lookup (next : Nat) (args : Export)

private def dispatch (m : Memory) (f : Frame) (next r12 pos : Nat) (id : Option Nat) : Next :=
  match id with
  | none => .rejected next
  | some i =>
    if i ≥ f.size then .rejected next else
    let inst := f.instances + 8*((i*26) % 2^64)
    let kind := if m.word ((pos+16) % 2^64) = 0 then 3 else 0
    .lookup next ⟨i,r12,m.word ((inst+96) % 2^64),m.word ((inst+112) % 2^64),
      m.word (pos % 2^64),m.word ((pos+8) % 2^64),kind⟩

def run (m : Memory) (f : Frame) : Option Next := do
  guard checked
  if f.index ≥ f.count then return .finished 2361
  let next := (f.index+1) % 2^64
  let r12 := (f.index*7) % 2^64
  let pos := f.items + 8*r12
  return dispatch m f next r12 pos (← select m f pos)

theorem finished (m : Memory) (f : Frame) (endOfList : f.index = f.count) :
    run m f = some (.finished 2361) := by
  simp [run, guard, matched, endOfList]

def expected (m : Memory) (f : Frame) (args : Option (List Nat)) (id : Option Nat) : Next :=
  match id with
  | none => .rejected (f.index+1)
  | some i =>
    if i < f.size then
      let inst := f.instances + 208*i
      let pos := f.items + 56*f.index
      .lookup (f.index+1) ⟨i,f.index*7,m.word (inst+96),m.word (inst+112),
        m.word pos,m.word (pos+8),if args.isSome then 0 else 3⟩
    else .rejected (f.index+1)

private theorem checkedExport (m : Memory) (f : Frame) (args : Option (List Nat)) (id : Option Nat)
    (room : f.items + 56*f.index + 56 < 2^64) (inside : f.instances + 208*f.size < 2^64)
    (stored : argsAt m (f.items + 56*f.index) args) :
    dispatch m f (f.index+1) (f.index*7) (f.items + 56*f.index) id = expected m f args id := by
  cases id with
  | none => rfl
  | some i =>
    by_cases valid : i < f.size
    · have kind : (if m.word (f.items + 56*f.index + 16) = 0 then 3 else 0) =
          if args.isSome then 0 else 3 := by
        cases args with
        | none => exact if_pos stored
        | some xs => exact if_neg stored.1
      have stride : 8*(i*26) = 208*i := by omega
      simp only [dispatch, expected, if_pos valid, if_neg (Nat.not_le.mpr valid),
        Nat.mod_eq_of_lt (show i*26 < 2^64 by omega), stride,
        Nat.mod_eq_of_lt (show f.instances + 208*i + 96 < 2^64 by omega),
        Nat.mod_eq_of_lt (show f.instances + 208*i + 112 < 2^64 by omega),
        Nat.mod_eq_of_lt (show f.items + 56*f.index < 2^64 by omega),
        Nat.mod_eq_of_lt (show f.items + 56*f.index + 8 < 2^64 by omega),
        Nat.mod_eq_of_lt (show f.items + 56*f.index + 16 < 2^64 by omega),kind]
    · simp [dispatch, expected, valid, Nat.le_of_not_lt valid]

theorem result (m : Memory) (f : Frame) (all : List I) (trapped : Bool)
    (args target : Option (List Nat)) (available : f.index < f.count)
    (room : f.items + 56*f.index + 56 < 2^64)
    (size : f.size = all.length) (inside : f.instances + 208*f.size < 2^64)
    (layout : Lookup.layout keyOf (heap m) f.instances all)
    (flag : f.failed % 256 = trapped.toNat)
    (provider : targetAt m (f.items + 56*f.index) target)
    (payload : argsAt m (f.items + 56*f.index) args) :
    run m f = some (expected m f args (request_id keyOf all f.main trapped target)) := by
  have hit := selected keyOf m f _ all trapped target room size (by omega) layout flag provider
  have stride : 8*(f.index*7) = 56*f.index := by omega
  simp only [run, guard, matched, if_true, pure_bind, if_neg (Nat.not_le.mpr available),
    Nat.mod_eq_of_lt (show f.index+1 < 2^64 by omega),
    Nat.mod_eq_of_lt (show f.index*7 < 2^64 by omega), stride, hit, Option.bind_eq_bind,
    Option.some_bind, checkedExport m f args _ room inside payload]
  rfl

-- Conditional on successful function resolution and a preserved
-- request slice, the later block loads the pointer and length into
-- R8 and R9. The intervening export and address lookups are separate.
def loadArgs (m : Memory) (ptr r12 : Nat) : Option (Nat × Nat) := do
  guard checked
  let pos := ptr + 8*r12
  return (m.word ((pos+16) % 2^64),m.word ((pos+32) % 2^64))

theorem arguments (m : Memory) (ptr i : Nat) (args : List Nat)
    (room : ptr + 56*i + 56 < 2^64) (data : argsAt m (ptr + 56*i) (some args)) :
    ∃ p xs, loadArgs m ptr (i*7) = some (p,args.length) ∧
      p ≠ 0 ∧ p + 8*args.length < 2^64 ∧ Arguments.words (heap m) p xs ∧ xs.map BitVec.toNat = args := by
  obtain ⟨nonzero,bound,size,xs,words,eq⟩ := data
  refine ⟨_,xs,?_,nonzero,bound,words,eq⟩
  simp [loadArgs, guard, matched, show 8*(i*7) = 56*i by omega,
    Nat.mod_eq_of_lt (show ptr+56*i+16 < 2^64 by omega),
    Nat.mod_eq_of_lt (show ptr+56*i+32 < 2^64 by omega), size]

-- Input frame at the first loop test. The incoming fuel pointer
-- refers to the three words assembled by Transfer.main.
structure Initial where
  rsp : Nat
  frame : Frame
  store : Nat
  fuel : Nat × Nat × Nat
  pages : Nat
  results : Nat × Nat × Nat

def enter (limit rsp : Nat) (b : Transfer.Batch) : Option Initial := do
  guard checked
  guard (limit+448 ≤ rsp ∧ rsp < 2^63 ∧ b.pc = Invoke.requestsOffset)
  let (all,len,id,hidden,store,items) := b.regs
  let (n,ptr,pages) := b.slots
  guard (ptr = rsp+272)
  return ⟨rsp-448,⟨all,len,id,hidden,items,n,0⟩,store,b.fuel,pages,(16,0,0)⟩

theorem entered (j : Input) (limit rsp id : Nat) (r : Wrapper.Regs)
    (room : limit+448 ≤ rsp) (user : rsp < 2^63) :
    let flag := (Invocation.failed j.expect).toNat
    let b := Transfer.Batch.mk Invoke.requestsOffset (r.rax,r.rcx,id,flag,r.rsi,j.requests)
      (j.items.length,rsp+272,j.pages) (r.rdi,r.r8,r.r9)
    enter limit rsp b = some ⟨rsp-448,⟨r.rax,r.rcx,id,flag,j.requests,j.items.length,0⟩,
      r.rsi,(r.rdi,r.r8,r.r9),j.pages,(16,0,0)⟩ := by
  simp [enter, matched, guard, room, user]

private theorem record (m : Memory) (ptr i : Nat) (xs : List Command.Request)
    (name : List Nat) (args target : Option (List Nat)) (stored : itemsAt m ptr xs)
    (atIndex : xs[i]? = some (name,args,target)) :
    let pos := ptr + 56*i
    pos+56 < 2^64 ∧ m.word (pos+8) = name.length ∧ Compare.bytes m.byte (m.word pos) name ∧
    argsAt m pos args ∧ targetAt m pos target := by
  induction xs generalizing ptr i with
  | nil => simp at atIndex
  | cons item rest ih =>
    obtain ⟨key,params,provider⟩ := item
    obtain ⟨room,len,data,payload,selector,tail⟩ := stored
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at atIndex
      obtain ⟨rfl,rfl,rfl⟩ := atIndex
      exact ⟨room,len,data,payload,selector⟩
    | succ i =>
      rw [List.getElem?_cons_succ] at atIndex
      simp only [show ptr + 56*(i+1) = ptr+56+56*i by omega]
      exact ih _ i tail atIndex

-- This is local to each reached index. The intervening calls still
-- have to preserve the slices and return to one of the loop tests.
theorem item (m : Memory) (f : Frame) (all : List I) (trapped : Bool)
    (xs : List Command.Request) (name : List Nat) (args target : Option (List Nat))
    (size : f.size = all.length) (inside : f.instances + 208*f.size < 2^64)
    (layout : Lookup.layout keyOf (heap m) f.instances all)
    (flag : f.failed % 256 = trapped.toNat)
    (count : f.count = xs.length) (stored : itemsAt m f.items xs)
    (atIndex : xs[f.index]? = some (name,args,target)) :
    let pos := f.items + 56*f.index
    run m f = some (expected m f args (request_id keyOf all f.main trapped target)) ∧
    m.word (pos+8) = name.length ∧ Compare.bytes m.byte (m.word pos) name ∧
    ∀ values, args = some values → ∃ p vs,
      loadArgs m f.items (f.index*7) = some (p,values.length) ∧ p ≠ 0 ∧
      p+8*values.length < 2^64 ∧ Arguments.words (heap m) p vs ∧ vs.map BitVec.toNat = values := by
  obtain ⟨room,len,data,payload,provider⟩ := record m _ _ _ _ _ _ stored atIndex
  have available : f.index < f.count := by
    rw [count]
    exact List.getElem?_eq_some_iff.mp atIndex |>.choose
  refine ⟨result keyOf _ _ _ _ _ _ available room size inside layout flag provider payload,len,data,?_⟩
  rintro values rfl
  exact arguments _ _ _ _ room payload

def returnIndex (rax : Nat) : Option (Option Nat) := do
  guard checked
  return if rax % 2^32 = 1 then some (rax / 2^32) else none

theorem decoded (rax : Nat) :
    returnIndex rax = some (if rax % 2^32 = 1 then some (rax / 2^32) else none) := by
  simp [returnIndex,guard,matched]

end Request
