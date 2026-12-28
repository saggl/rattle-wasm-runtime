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

def install (world : World I S) (key : List Nat) : Provider → Result (World I S) Fault
  | WasmModule bytes => c.instantiate world key bytes Success
  | Bytes bytes => c.input_provider world key bytes
  | Sink limit => c.output_provider world key limit

def providers (done : World I S → Origin) (world : World I S) : Providers → Origin
  | [] => done world
  | (key, source) :: rest =>
    match world.1.findIdx? (fun m => Lookup.text_eq (c.keyOf m) key) with
    | some _ => .duplicate
    | none =>
      match install c world key source with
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
      cases source <;> simp only [install]
      all_goals split <;> first | rfl | apply ih

def finish (input : List Nat) (expect : Expect) (items : List Request)
    (pages : Nat) (world : World I S) : Origin :=
  match c.instantiate world [] input expect with
  | Err fault => Origin.mainFailed fault
  | Ok (instances, store, remaining) =>
    let failed := match expect with | Success => false | _ => true
    .requested (c.requests instances world.1.length failed store remaining pages [] items)

def route (xs : Providers) (input : List Nat) (expect : Expect)
    (items : List Request) (budget : Option Nat) (pages : Nat) :=
  providers c (finish c input expect items pages) ([], c.empty_store pages, (budget, 0)) xs

theorem report (xs : Providers) (input : List Nat) (expect : Expect)
    (items : List Request) (budget : Option Nat) (pages : Nat) :
    (route c xs input expect items budget pages).report = invoke c xs input expect items budget pages := by
  unfold route invoke
  rw [providers_report]
  unfold finish
  split
  · rfl
  · split <;> rfl

-- Dispatch in wasm::execute::invoke. Both the initial JAE and
-- the loop's JB compare the provider index and count on the stack.
def lookupOffset : Nat := 1872
def headOffset : Nat := 384
def headCode : List Nat :=
  [0x48, 0x8b, 0x4c, 0x24, 0x50, 0x48, 0x3b, 0x4c, 0x24, 0x48, 0x0f, 0x83,
   0x1b, 0x04, 0x00, 0x00, 0x48, 0x8d, 0x41, 0x01, 0x48, 0x89, 0x44, 0x24,
   0x50, 0x4c, 0x6b, 0xe1, 0x06, 0x48, 0x8b, 0xbc, 0x24, 0xc0, 0x00, 0x00,
   0x00, 0x48, 0x8b, 0xb4, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x4a, 0x8b, 0x54,
   0xe5, 0x00, 0x4a, 0x8b, 0x4c, 0xe5, 0x08, 0xe8, 0x94, 0x05, 0x00, 0x00,
   0x48, 0x8b, 0xc8, 0x83, 0xf9, 0x01, 0x75, 0x72]

def kindOffset : Nat := 566
def kindCode : List Nat :=
  [0x4a, 0x8b, 0x44, 0xe5, 0x10, 0x48, 0x89, 0x44, 0x24, 0x58, 0x83, 0x7c,
   0x24, 0x58, 0x00, 0x0f, 0x85, 0xfa, 0x00, 0x00, 0x00]

def hostOffset : Nat := 837
def hostCode : List Nat :=
  [0x83, 0x7c, 0x24, 0x58, 0x01, 0x0f, 0x85, 0xf1, 0x00, 0x00, 0x00]

def backOffset : Nat := 1435
def backCode : List Nat :=
  [0x48, 0x8b, 0x4c, 0x24, 0x50, 0x48, 0x3b, 0x4c, 0x24, 0x48, 0x0f, 0x82,
   0xe5, 0xfb, 0xff, 0xff]

namespace Visit

private def test := [0x48,0x8b,0x4c,0x24,80,0x48,0x3b,0x4c,0x24,72]

-- The first comparison skips the loop on an empty list. The back
-- edge instead jumps into its body for each subsequent descriptor.
private def edges (again : Bool) : Option (Nat × Nat) := do
  let code := if again then backCode else headCode
  guard (code.take 10 = test)
  match code.drop 10 with
  | [0x0f,0x82,a,b,255,255] =>
    guard again
    let next := backOffset + 16
    guard (b ≥ 128 ∧ 65536 ≤ next + a + 256*b)
    return (next+a+256*b-65536,next)
  | 0x0f :: 0x83 :: a :: b :: 0 :: 0 :: _ =>
    guard (!again)
    let next := headOffset + 16
    return (next,next+a+256*b)
  | _ => none

private theorem tested (again : Bool) : edges again = some (400,1451) := by
  cases again <;> decide

private structure Probe where
  stride : Nat
  target : Nat
  tag : Nat
  duplicate : Nat
  inspect : Nat
  deriving DecidableEq

private def probe (pc : Nat) : Option Probe := do
  guard (pc = headOffset + 16)
  -- LEA RAX,[RCX+1]; MOV [RSP+80],RAX; IMUL R12,RCX,k.
  -- Load the instance slice at +192/+208 and the two name words
  -- through [RBP+8*R12]. Compare the returned tag in ECX.
  let 0x48 :: 0x8d :: 0x41 :: 1 :: 0x48 :: 0x89 :: 0x44 :: 0x24 :: 80 :: 0x4c :: 0x6b :: 0xe1 :: k ::
      0x48 :: 0x8b :: 0xbc :: 0x24 :: 192 :: 0 :: 0 :: 0 :: 0x48 :: 0x8b :: 0xb4 :: 0x24 :: 208 :: 0 :: 0 :: 0 ::
      0x4a :: 0x8b :: 0x54 :: 0xe5 :: 0 :: 0x4a :: 0x8b :: 0x4c :: 0xe5 :: 8 :: 0xe8 :: a :: b :: 0 :: 0 ::
      0x48 :: 0x8b :: 0xc8 :: 0x83 :: 0xf9 :: tag :: 0x75 :: d :: [] := headCode.drop 16 | none
  guard (k < 128 ∧ tag < 128 ∧ d < 128)
  return ⟨k,pc+44+a+256*b,tag,pc+52,pc+52+d⟩

private theorem probed : probe 400 = some ⟨6,lookupOffset,1,452,566⟩ := by decide

private def handler (pc tag : Nat) : Option Nat := do
  guard (pc = kindOffset)
  -- MOV [RSP+88],[record+16] via RAX, then two 32-bit tests.
  let [0x4a,0x8b,0x44,0xe5,16,0x48,0x89,0x44,0x24,88,
       0x83,0x7c,0x24,88,m,0x0f,0x85,d,0,0,0] := kindCode | none
  guard (m < 128)
  if tag % 2^32 = m then return pc+21
  guard (pc+21+d = hostOffset)
  let [0x83,0x7c,0x24,88,b,0x0f,0x85,e,0,0,0] := hostCode | none
  guard (b < 128)
  return if tag % 2^32 = b then hostOffset+11 else hostOffset+11+e

def tag : Provider → Nat
  | .WasmModule _ => 0
  | .Bytes _ => 1
  | .Sink _ => 2

def entry : Provider → Nat
  | .WasmModule _ => 587
  | .Bytes _ => 848
  | .Sink _ => 1089

private theorem selected (p : Provider) (n : Nat) (valid : n % 2^32 = tag p) :
    handler 566 n = some (entry p) := by
  cases p <;> simp [handler, guard, kindOffset, hostOffset, kindCode, hostCode, valid, tag, entry]

-- Project the live words of the frame. RBP points to the host's
-- array, while the instance slice changes after each installation.
structure Frame where
  rbp : Nat
  count : Nat
  index : Nat
  instances : Nat
  size : Nat

def run (h : Load.Heap) (again : Bool) (f : Frame) : Option (Nat × Nat × Option Nat) := do
  let (more,finish) ← edges again
  if f.index ≥ f.count then return (finish,f.index,none)
  let b ← probe more
  guard (b.target = lookupOffset)
  let next := (f.index + 1) % 2^64
  let r12 := (f.index * b.stride) % 2^64
  let pos := f.rbp + r12*8
  let name ← h.word (pos % 2^64)
  let len ← h.word ((pos+8) % 2^64)
  let (rax,_) ← Lookup.run Lookup.code h f.instances f.size name len
  if rax % 2^32 = b.tag then return (b.duplicate,next,some r12)
  let source ← h.word ((pos+16) % 2^64)
  let pc ← handler b.inspect source
  return (pc,next,some r12)

theorem finished (h : Load.Heap) (again : Bool) (f : Frame) (endOfList : f.index = f.count) :
    run h again f = some (1451,f.index,none) := by
  simp [run, tested, endOfList]

-- Six words per input provider, including a two-word name and a
-- variant tag. No payload reads are needed to select the handler.
def record (h : Load.Heap) (base index : Nat) (name : List Nat) (source : Provider) :=
  let pos := base + index * 48
  ∃ ptr n, h.word pos = some ptr ∧ h.word (pos+8) = some name.length ∧
    Compare.bytes h.byte ptr name ∧ h.word (pos+16) = some n ∧ n % 2^32 = tag source

def ready (h : Load.Heap) (f : Frame) (instances : List I) :=
  f.size = instances.length ∧ f.instances + 208*f.size < 2^64 ∧
  Lookup.layout c.keyOf h f.instances instances

def destination (instances : List I) (name : List Nat) (source : Provider) :=
  match instances.findIdx? (fun m => Lookup.text_eq (c.keyOf m) name) with
  | some _ => 452
  | none => entry source

theorem dispatch (h : Load.Heap) (again : Bool) (f : Frame) (instances : List I)
    (name : List Nat) (source : Provider) (available : f.index < f.count)
    (bound : f.rbp + f.count*48 < 2^64) (view : ready c h f instances)
    (item : record h f.rbp f.index name source) :
    run h again f = some (destination c instances name source, f.index+1, some (f.index*6)) := by
  obtain ⟨len, fits, layout⟩ := view
  obtain ⟨ptr, n, key, size, bytes, kind, low⟩ := item
  rw [len] at fits
  have lookup := Lookup.result c.keyOf h f.instances ptr instances name bytes fits layout
  rw [Lookup.first] at lookup
  have index : (f.index + 1) % 2^64 = f.index + 1 := Nat.mod_eq_of_lt (by omega)
  have units : f.index * 6 % 2^64 = f.index * 6 := Nat.mod_eq_of_lt (by omega)
  have stride : f.index * 6 * 8 = f.index * 48 := by omega
  have at0 : (f.rbp + f.index*48) % 2^64 = f.rbp + f.index*48 := Nat.mod_eq_of_lt (by omega)
  have at8 : (f.rbp + f.index*48 + 8) % 2^64 = f.rbp + f.index*48 + 8 := Nat.mod_eq_of_lt (by omega)
  have at16 : (f.rbp + f.index*48 + 16) % 2^64 = f.rbp + f.index*48 + 16 := Nat.mod_eq_of_lt (by omega)
  simp only [run, tested, Option.bind_eq_bind, Option.some_bind, if_neg (Nat.not_le.mpr available),
    probed, guard, if_true, pure_bind, index, units, stride, at0, at8, key, size, len, lookup, destination]
  cases instances.findIdx? (fun m => Lookup.text_eq (c.keyOf m) name) with
  | some i => rfl
  | none => simp [Lookup.answer, at16, kind, selected source n low]

-- Between visits we assume the installer returns the specified
-- world and makes its instance descriptors readable. Require a view
-- only at indices actually reached, including a duplicate or failed installation.
structure Image where
  heap : Load.Heap
  base : Nat

variable (image : Nat → World I S → Image) (base : Nat)

def readable : Nat → World I S → Providers → Prop
  | _, _, [] => True
  | i, w, (key, source) :: rest =>
    let v := image i w
    let f : Frame := ⟨base, i+rest.length+1, i, v.base, w.1.length⟩
    ready c v.heap f w.1 ∧ record v.heap base i key source ∧
    ∀ next, load_providers c w [(key, source)] = Ok next → readable (i+1) next rest

-- Only a taken handler can install its payload. The helper bodies
-- and the transfers between handlers and the back edge are abstract.
def visit (done : World I S → Origin) (count : Nat) :
    Nat → World I S → Providers → Option Origin
  | i, w, [] => do
    let v := image i w
    let (pc, _) ← run v.heap (decide (i ≠ 0)) ⟨base,count,i,v.base,w.1.length⟩
    guard (pc = 1451)
    return done w
  | i, w, (key, source) :: rest => do
    let v := image i w
    let (pc, next, _) ← run v.heap (decide (i ≠ 0)) ⟨base,count,i,v.base,w.1.length⟩
    if pc = 452 then return .duplicate
    guard (pc = entry source)
    match install c w key source with
    | Err fault => return .providerFailed fault
    | Ok world => visit done count next world rest

private theorem visits (done : World I S → Origin) (count i : Nat)
    (w : World I S) (xs : Providers) (remaining : i + xs.length = count)
    (bound : base + count*48 < 2^64) (valid : readable c image base i w xs) :
    visit c image base done count i w xs = some (providers c done w xs) := by
  induction xs generalizing i w with
  | nil =>
    simp only [length_nil, Nat.add_zero] at remaining
    let f : Frame := ⟨base,count,i,(image i w).base,w.1.length⟩
    simp [visit, finished _ _ f remaining, guard, providers]
  | cons item rest ih =>
    obtain ⟨key, source⟩ := item
    obtain ⟨view, desc, more⟩ := valid
    simp only [length_cons] at remaining
    let v := image i w
    let f : Frame := ⟨base,count,i,v.base,w.1.length⟩
    have branch := dispatch c v.heap (decide (i ≠ 0)) f w.1 key source
      (show i < count by omega) bound view desc
    simp only [visit, branch, destination, providers, Option.bind_eq_bind, Option.some_bind]
    cases hit : w.1.findIdx? (fun m => Lookup.text_eq (c.keyOf m) key) with
    | some idx => rfl
    | none =>
      have fresh : entry source ≠ 452 := by cases source <;> simp [entry]
      simp only [if_neg fresh, guard, if_true, pure_bind]
      cases ok : install c w key source with
      | Err fault => rfl
      | Ok world =>
        apply ih _ _ (by omega) _
        apply more
        simp only [load_providers, Lookup.first, hit]
        cases source <;> simp only [install] at ok <;> simp only [ok, load_providers]

theorem result (xs : Providers) (input : List Nat) (expect : Expect)
    (items : List Request) (budget : Option Nat) (pages : Nat)
    (bound : base + xs.length*48 < 2^64)
    (valid : readable c image base 0 ([], c.empty_store pages, (budget, 0)) xs) :
    let done := finish c input expect items pages
    let initial := ([], c.empty_store pages, (budget, 0))
    let chosen := route c xs input expect items budget pages
    visit c image base done xs.length 0 initial xs = some chosen ∧
      chosen.report = invoke c xs input expect items budget pages := by
  exact ⟨visits c image base _ _ _ _ xs (by simp) bound valid,
    report c xs input expect items budget pages⟩

end Visit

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
