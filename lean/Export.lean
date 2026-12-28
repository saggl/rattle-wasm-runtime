-- SPDX-License-Identifier: Apache-2.0
import Request

namespace Export
open Invocation
open Lookup (text_eq)
open Integer (eqb)

abbrev Item := List Nat × Nat × Nat

-- Begin AnTT equations
def exported : List Item → List Nat → Nat → Option Nat
  | [], _, _ => none
  | (item :: rest), name, kind =>
    cond (text_eq item.1 name && eqb item.2.1 kind) (some item.2.2) (exported rest name kind)
-- End AnTT equations

-- wasm::linking::exported, including its call to rattle_compare.
def compareOffset : Nat := 117776
def code : List Nat :=
  [0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x48, 0x83, 0xec, 0x28, 0x4c, 0x39,
   0xfc, 0x0f, 0x8c, 0x5d, 0x28, 0x01, 0x00, 0x41, 0x0f, 0xb6, 0xc0, 0x48,
   0x89, 0x04, 0x24, 0x48, 0x89, 0x54, 0x24, 0x08, 0x48, 0x89, 0x4c, 0x24,
   0x10, 0x48, 0x8b, 0xdf, 0x4c, 0x8b, 0xee, 0x45, 0x33, 0xe4, 0x49, 0x8b,
   0xcc, 0x49, 0x3b, 0xcd, 0x73, 0x51, 0x4c, 0x8d, 0x61, 0x01, 0x48, 0x8d,
   0x2c, 0x49, 0x48, 0x8b, 0x54, 0xeb, 0x08, 0x48, 0x8b, 0x3c, 0xeb, 0x48,
   0x3b, 0x54, 0x24, 0x10, 0x75, 0xe0, 0x48, 0x8b, 0x74, 0x24, 0x08, 0xe8,
   0xb8, 0xcb, 0x01, 0x00, 0x4c, 0x8b, 0xd0, 0x45, 0x85, 0xd2, 0x75, 0xce,
   0x0f, 0xb6, 0x4c, 0xeb, 0x10, 0x3b, 0x0c, 0x24, 0x75, 0xc4, 0x8b, 0x5c,
   0xeb, 0x14, 0x48, 0x8b, 0xcb, 0x48, 0xc1, 0xe1, 0x20, 0x48, 0x83, 0xc9,
   0x01, 0x48, 0x8b, 0xc1, 0x48, 0x83, 0xc4, 0x28, 0x41, 0x5d, 0x41, 0x5c,
   0x5d, 0x5b, 0xc3, 0x33, 0xc0, 0x48, 0x83, 0xc4, 0x28, 0x41, 0x5d, 0x41,
   0x5c, 0x5d, 0x5b, 0xc3]

private def leave := [0x48,0x83,0xc4,40,0x41,0x5d,0x41,0x5c,0x5d,0x5b,0xc3]

-- The loop test is at +46. Equal lengths enter the comparison.
-- All three mismatches jump back to the same test.
private def block :=
  [0x53,0x55,0x41,0x54,0x41,0x55,0x48,0x83,0xec,40,0x4c,0x39,0xfc,0x0f,0x8c] ++
  Transfer.rel 19 (Transfer.overflowOffset - Invoke.batchOffset - Request.exportOffset) ++
  [0x41,0x0f,0xb6,0xc0,0x48,0x89,4,0x24,0x48,0x89,0x54,0x24,8,0x48,0x89,0x4c,0x24,16,
   0x48,0x8b,0xdf,0x4c,0x8b,0xee,0x45,0x33,0xe4,
   0x49,0x8b,0xcc,0x49,0x3b,0xcd,0x73,135-54,0x4c,0x8d,0x61,1,0x48,0x8d,0x2c,0x49,
   0x48,0x8b,0x54,0xeb,8,0x48,0x8b,0x3c,0xeb,0x48,0x3b,0x54,0x24,16,0x75,256+46-78,
   0x48,0x8b,0x74,0x24,8,0xe8] ++ Transfer.rel 88 compareOffset ++
  [0x4c,0x8b,0xd0,0x45,0x85,0xd2,0x75,256+46-96,
   0x0f,0xb6,0x4c,0xeb,16,0x3b,0x0c,0x24,0x75,256+46-106,
   0x8b,0x5c,0xeb,20,0x48,0x8b,0xcb,0x48,0xc1,0xe1,32,0x48,0x83,0xc9,1,0x48,0x8b,0xc1] ++
  leave ++ [0x33,0xc0] ++ leave

private theorem matched : block = code := by decide

private def probe (m : Memory) (pos key len kind : Nat) : Option Bool := do
  let size := m.word ((pos+8) % 2^64)
  let ptr := m.word (pos % 2^64)
  if size ≠ len then return false
  let r ← Compare.run m.byte ptr key size
  if r % 2^32 ≠ 0 then return false
  return (m.raw ((pos+16) % 2^64)).toNat == kind

private def pack (index : Nat) := ((index * 2^32) % 2^64) ||| 1

private def loop (m : Memory) (base count key len kind : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel+1, i => do
    if i ≥ count then return 0
    let pos := base + 8*((i+2*i) % 2^64)
    if ← probe m pos key len kind then return pack (Relocate.dword m.raw ((pos+20) % 2^64))
    loop m base count key len kind fuel ((i+1) % 2^64)

def run (m : Memory) (base count key len kind : Nat) : Option Nat := do
  guard (block = code)
  loop m base count key len (kind % 256) (count+1) 0

def layout (m : Memory) : Nat → List Item → Prop
  | _, [] => True
  | pos, (name,kind,index) :: rest =>
    Compare.bytes m.byte (m.word pos) name ∧ m.word (pos+8) = name.length ∧
    (m.raw (pos+16)).toNat = kind ∧ Relocate.dword m.raw (pos+20) = index ∧
    layout m (pos+24) rest

def answer : Option Nat → Nat
  | none => 0
  | some index => index * 2^32 + 1

private theorem packed (x : Nat) (fits : x < 2^32) : pack x = answer (some x) := by
  rw [pack, answer, Nat.mod_eq_of_lt (show x * 2^32 < 2^64 by omega)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  cases i with
  | zero => simp [Nat.testBit_zero]; omega
  | succ i =>
    have same : (x*2^32+1)/2 = (x*2^32)/2 := by omega
    simp [Nat.testBit_add_one, same]

private theorem probed (m : Memory) (pos key a b : Nat) (xs ys : List Nat)
    (room : pos+24 < 2^64)
    (stored : Compare.bytes m.byte (m.word pos) xs) (query : Compare.bytes m.byte key ys)
    (size : m.word (pos+8) = xs.length) (kind : (m.raw (pos+16)).toNat = a) :
    probe m pos key ys.length b = some (text_eq xs ys && eqb a b) := by
  simp only [probe, Nat.mod_eq_of_lt (show pos+8 < 2^64 by omega),
    Nat.mod_eq_of_lt (show pos < 2^64 by omega), Nat.mod_eq_of_lt (show pos+16 < 2^64 by omega),
    kind, size, text_eq, eqb]
  by_cases len : xs.length = ys.length
  · obtain ⟨r,call,zero⟩ := Compare.result _ _ _ _ _ stored query len
    simp [← len, call, zero]
    by_cases same : xs = ys <;> simp [same]
  · have ne : xs ≠ ys := fun same => len (congrArg List.length same)
    simp [len, ne]

private theorem scan (m : Memory) (base count key kind : Nat) (name : List Nat)
    (bytes : Compare.bytes m.byte key name) (bound : base + 24*count < 2^64)
    (rest : List Item) (i : Nat) (remaining : i + rest.length = count)
    (data : layout m (base+24*i) rest) :
    loop m base count key name.length kind (rest.length+1) i =
      some (answer (exported rest name kind)) := by
  induction rest generalizing i with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at remaining
    simp [loop, remaining, exported, answer]
  | cons item rest ih =>
    obtain ⟨xs,a,x⟩ := item
    obtain ⟨stored,size,tag,index,tail⟩ := data
    simp only [List.length_cons] at remaining
    have room : base+24*i+24 < 2^64 := by omega
    have hit := probed m _ _ a kind xs name room stored bytes size tag
    have stride : 8*(i+2*i) = 24*i := by omega
    have fits : x < 2^32 := index ▸ Relocate.dwordFits m.raw _
    rw [show base+24*i+24 = base+24*(i+1) by omega] at tail
    have more := ih (i+1) (by omega) tail
    rw [List.length_cons, loop, if_neg (by omega), exported]
    simp only [Nat.mod_eq_of_lt (show i+2*i < 2^64 by omega), stride, hit,
      Option.bind_eq_bind, Option.some_bind, Nat.mod_eq_of_lt (show base+24*i+20 < 2^64 by omega),
      Nat.mod_eq_of_lt (show i+1 < 2^64 by omega), more, index, packed x fits]
    cases text_eq xs name && eqb a kind <;> rfl

theorem result (m : Memory) (base key kind : Nat) (xs : List Item) (name : List Nat)
    (fits : kind < 256) (query : Compare.bytes m.byte key name)
    (bound : base + 24*xs.length < 2^64) (data : layout m base xs) :
    run m base xs.length key name.length kind = some (answer (exported xs name kind)) := by
  simp only [run, guard, matched, if_true, pure_bind, Nat.mod_eq_of_lt fits]
  exact scan m base _ key kind name query bound xs 0 (by simp) data

def resolve (m : Memory) (f : Request.Frame) : Option (Option (Nat × Nat × Nat)) := do
  let .lookup _ a ← Request.run m f | return none
  let rax ← run m a.ptr a.count a.name a.length a.kind
  let some index ← Request.returnIndex rax | return none
  return some (a.id,a.kind,index)

-- A vector hypothesis for each instance, independent of which one
-- the provider selector chooses and which export name is queried.
def vectors (m : Memory) (f : Request.Frame) (exports : Nat → List Item) :=
  ∀ i, i < f.size →
    let pos := f.instances + 208*i
    let ptr := m.word (pos+96)
    m.word (pos+112) = (exports i).length ∧ ptr + 24*(exports i).length < 2^64 ∧
    layout m ptr (exports i)

def found (count kind : Nat) (exports : Nat → List Item) (name : List Nat)
    (id : Option Nat) : Option (Nat × Nat × Nat) := do
  let i ← id
  guard (i < count)
  let index ← exported (exports i) name kind
  return (i,kind,index)

private theorem unpack (id : Option Nat) :
    Request.returnIndex (answer id) = some id := by
  rw [Request.decoded]
  cases id with
  | none => rfl
  | some i =>
    rw [answer, if_pos (by omega)]
    congr 2
    omega

-- Compose the request selector, the export scan and the caller's
-- tag test. An absent provider, out-of-range instance or missing
-- export leads to no address lookup.
theorem item {I : Type} (keyOf : I → List Nat) (m : Memory) (f : Request.Frame)
    (all : List I) (trapped : Bool) (xs : List Command.Request)
    (name : List Nat) (args target : Option (List Nat)) (exports : Nat → List Item)
    (size : f.size = all.length) (inside : f.instances + 208*f.size < 2^64)
    (instances : Lookup.layout keyOf (Request.heap m) f.instances all)
    (flag : f.failed % 256 = trapped.toNat)
    (count : f.count = xs.length) (stored : itemsAt m f.items xs)
    (atIndex : xs[f.index]? = some (name,args,target)) (fields : vectors m f exports) :
    resolve m f = some (found f.size (if args.isSome then 0 else 3) exports name
      (Request.request_id keyOf all f.main trapped target)) := by
  obtain ⟨step,len,query,_⟩ :=
    Request.item keyOf m f all trapped xs name args target size inside instances flag count stored atIndex
  simp only [resolve, step, Request.expected, found]
  cases Request.request_id keyOf all f.main trapped target with
  | none => rfl
  | some i =>
    by_cases valid : i < f.size
    · obtain ⟨n,bound,entries⟩ := fields i valid
      let k := if args.isSome then 0 else 3
      have call := result m _ _ k (exports i) name (by unfold k; split <;> decide) query bound entries
      simp only [if_pos valid, Option.bind_eq_bind, Option.some_bind, n, len, call, unpack,
        guard, pure_bind]
      cases exported (exports i) name k <;> rfl
    · simp [valid,guard]; rfl

end Export
