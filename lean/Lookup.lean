-- SPDX-License-Identifier: Apache-2.0
import Load
import Constant

namespace Lookup
open List
variable {I : Type} (keyOf : I → List Nat)

def text_eq (a b : List Nat) := decide (a = b)

-- Begin AnTT equations
def provider : List I → List Nat → List I → Option Nat
  | _, _, [] => none
  | all, name, m :: rest =>
    cond (text_eq (keyOf m) name) (some (length all - length (m :: rest))) (provider all name rest)
-- End AnTT equations

-- Even with repeated names the index is that of the first matching
-- instance. The library search increments its index as the list shrinks.
theorem first (all : List I) (name : List Nat) :
    provider keyOf all name all = all.findIdx? (fun m => text_eq (keyOf m) name) := by
  suffices ∀ rest : List I, ∀ i, i + rest.length = all.length →
      provider keyOf all name rest = rest.findIdx? (fun m => text_eq (keyOf m) name) i from
    this all 0 (by simp)
  intro rest
  induction rest with
  | nil => intros; rfl
  | cons m rest ih =>
    intro i index
    rw [provider, findIdx?_cons, cond_eq_if]
    simp only [length_cons] at index
    split
    · simp only [length_cons]; congr 1; omega
    · exact ih (i+1) (by omega)

-- wasm::linking::provider compares the first two words of each
-- instance descriptor with a separate byte slice.
def compareOffset : Nat := 167088
def code : List Nat :=
  [0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x48, 0x83, 0xec, 0x18, 0x4c, 0x39,
   0xfc, 0x0f, 0x8c, 0xfd, 0xe8, 0x01, 0x00, 0x48, 0x89, 0x34, 0x24, 0x48,
   0x89, 0x54, 0x24, 0x08, 0x4c, 0x8b, 0xe9, 0x4c, 0x8b, 0xe7, 0x48, 0x8b,
   0xee, 0x49, 0x8b, 0xcc, 0x48, 0x8b, 0xdd, 0x48, 0x85, 0xdb, 0x74, 0x5a,
   0x4c, 0x8d, 0xa1, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8d, 0x6b, 0xff, 0x48,
   0x8b, 0x79, 0x08, 0x48, 0x8b, 0x09, 0x49, 0x3b, 0xfd, 0x75, 0x38, 0x48,
   0x8b, 0xf2, 0x48, 0x8b, 0xd7, 0x48, 0x8b, 0xf9, 0xe8, 0x5b, 0x8c, 0x02,
   0x00, 0x4c, 0x8b, 0xd0, 0x48, 0x8b, 0x34, 0x24, 0x48, 0x8b, 0x54, 0x24,
   0x08, 0x45, 0x85, 0xd2, 0x75, 0x19, 0x48, 0x8b, 0xce, 0x48, 0x2b, 0xcb,
   0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xd1, 0x48, 0x83, 0xc4, 0x18,
   0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3, 0x49, 0x8b, 0xcc, 0x48, 0x8b,
   0xdd, 0x48, 0x85, 0xdb, 0x75, 0xa6, 0x33, 0xc0, 0x48, 0x83, 0xc4, 0x18,
   0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3]

private inductive Block where
  | start (more empty : Nat)
  | read (stride compare skip : Nat)
  | compare (target equal skip : Nat)
  | found (tag : Nat)
  | again (more done : Nat)
  | missing
  deriving DecidableEq

private def fetch (bs : List Nat) (pc : Nat) : Option Block :=
  match bs.drop pc with
  -- Save the slice length and search pointer across the comparison.
  -- TEST RBX,RBX; JE.
  | 0x53 :: 0x55 :: 0x41 :: 0x54 :: 0x41 :: 0x55 :: 0x48 :: 0x83 :: 0xec :: 24 ::
    0x4c :: 0x39 :: 0xfc :: 0x0f :: 0x8c :: 0xfd :: 0xe8 :: 1 :: 0 ::
    0x48 :: 0x89 :: 0x34 :: 0x24 :: 0x48 :: 0x89 :: 0x54 :: 0x24 :: 8 ::
    0x4c :: 0x8b :: 0xe9 :: 0x4c :: 0x8b :: 0xe7 :: 0x48 :: 0x8b :: 0xee ::
    0x49 :: 0x8b :: 0xcc :: 0x48 :: 0x8b :: 0xdd :: 0x48 :: 0x85 :: 0xdb :: 0x74 :: d :: _ =>
    if d < 128 then some (.start (pc+48) (pc+48+d)) else none
  -- LEA R12,[RCX+k]; LEA RBP,[RBX-1]; read length and pointer,
  -- then compare the name length with R13.
  | 0x4c :: 0x8d :: 0xa1 :: k :: 0 :: 0 :: 0 :: 0x48 :: 0x8d :: 0x6b :: 0xff ::
    0x48 :: 0x8b :: 0x79 :: 8 :: 0x48 :: 0x8b :: 9 :: 0x49 :: 0x3b :: 0xfd :: 0x75 :: d :: _ =>
    if d < 128 then some (.read k (pc+23) (pc+23+d)) else none
  -- RDI,RSI,RDX <- name pointer, search pointer, length.
  -- Call, restore RSI and RDX, TEST R10D,R10D and JNE.
  | 0x48 :: 0x8b :: 0xf2 :: 0x48 :: 0x8b :: 0xd7 :: 0x48 :: 0x8b :: 0xf9 ::
    0xe8 :: a :: b :: c :: 0 :: 0x4c :: 0x8b :: 0xd0 :: 0x48 :: 0x8b :: 0x34 :: 0x24 ::
    0x48 :: 0x8b :: 0x54 :: 0x24 :: 8 :: 0x45 :: 0x85 :: 0xd2 :: 0x75 :: d :: _ =>
    if d < 128 then some (.compare (pc+14+a+256*(b+256*c)) (pc+31) (pc+31+d)) else none
  -- Return tag in RAX, original length minus remaining length in RDX.
  | 0x48 :: 0x8b :: 0xce :: 0x48 :: 0x2b :: 0xcb :: 0xb8 :: tag :: 0 :: 0 :: 0 ::
    0x48 :: 0x8b :: 0xd1 :: 0x48 :: 0x83 :: 0xc4 :: 24 ::
    0x41 :: 0x5d :: 0x41 :: 0x5c :: 0x5d :: 0x5b :: 0xc3 :: _ => some (.found tag)
  | 0x49 :: 0x8b :: 0xcc :: 0x48 :: 0x8b :: 0xdd :: 0x48 :: 0x85 :: 0xdb :: 0x75 :: d :: _ =>
    if d ≥ 128 ∧ 256 ≤ pc+11+d then some (.again (pc+11+d-256) (pc+11)) else none
  | 0x33 :: 0xc0 :: 0x48 :: 0x83 :: 0xc4 :: 24 ::
    0x41 :: 0x5d :: 0x41 :: 0x5c :: 0x5d :: 0x5b :: 0xc3 :: _ => some .missing
  | _ => none

set_option maxRecDepth 4096
private theorem start : fetch code 0 = some (.start 48 138) := by decide
private theorem read : fetch code 48 = some (.read 208 71 127) := by decide
private theorem compare : fetch code 71 = some (.compare compareOffset 102 127) := by decide
private theorem found : fetch code 102 = some (.found 1) := by decide
private theorem again : fetch code 127 = some (.again 48 138) := by decide
private theorem missing : fetch code 138 = some .missing := by decide

open Load (Heap)
abbrev Compare := Nat → Nat → Nat → Option Nat

def bytes (h : Heap) (ptr : Nat) (name : List Nat) :=
  ptr + name.length < 2^64 ∧
  ∃ xs, Constant.slice h.byte ptr xs ∧ xs.map BitVec.toNat = name

def compares (h : Heap) (cmp : Compare) :=
  ∀ p q xs ys, bytes h p xs → bytes h q ys → xs.length = ys.length →
    ∃ r, cmp p q xs.length = some r ∧ (r % 2^32 = 0 ↔ xs = ys)

def layout (h : Heap) (ptr : Nat) : List I → Prop
  | [] => True
  | m :: more =>
    h.word (ptr+8) = some (keyOf m).length ∧
    (∃ p, h.word ptr = some p ∧ bytes h p (keyOf m)) ∧ layout h (ptr+208) more

private def probe (bs : List Nat) (cmp : Compare) (key len p n test skip : Nat) :
    Option Nat := do
  if n ≠ len then return skip
  let some (.compare target equal next) := fetch bs test | none
  guard (target = compareOffset)
  let r ← cmp p key n
  return if r % 2^32 = 0 then equal else next

-- Only RAX is live for None. In the Some case the second result is
-- the provider index returned in RDX.
abbrev Answer := Nat × Option Nat

private def loop (bs : List Nat) (h : Heap) (cmp : Compare) (count key len : Nat) :
    Nat → Nat → Nat → Nat → Option Answer
  | 0, _, _, _ => none
  | fuel+1, pc, ptr, left => do
    match ← fetch bs pc with
    | .missing => return (0, none)
    | .read stride test skip =>
      let n ← h.word ((ptr+8) % 2^64)
      let p ← h.word ptr
      let action ← probe bs cmp key len p n test skip
      match ← fetch bs action with
      | .found tag => return (tag, some ((count+2^64-left) % 2^64))
      | .again more done =>
        let next := (left + 2^64 - 1) % 2^64
        loop bs h cmp count key len fuel (if next = 0 then done else more)
          ((ptr+stride) % 2^64) next
      | _ => none
    | _ => none

def run (bs : List Nat) (h : Heap) (cmp : Compare) (base count key len : Nat) : Option Answer := do
  let some (.start more empty) := fetch bs 0 | none
  loop bs h cmp count key len (count+1) (if count = 0 then empty else more) base count

private theorem probed (h : Heap) (cmp : Compare) (key p : Nat) (xs ys : List Nat)
    (correct : compares h cmp) (stored : bytes h p xs) (query : bytes h key ys) :
    probe code cmp key ys.length p xs.length 71 127 =
      some (if xs = ys then 102 else 127) := by
  by_cases len : xs.length = ys.length
  · obtain ⟨r, call, zero⟩ := correct _ _ _ _ stored query len
    simp [probe, compare, guard, ← len, call, zero]
  · have ne : xs ≠ ys := fun same => len (congrArg List.length same)
    simp [probe, len, ne]

def answer (idx : Option Nat) : Answer := (idx.isSome.toNat, idx)

private theorem scan (h : Heap) (cmp : Compare) (ptr key : Nat) (all : List I) (name : List Nat)
    (correct : compares h cmp) (query : bytes h key name) (total : all.length < 2^64)
    (rest : List I) (len : rest.length ≤ all.length)
    (inside : ptr + 208*rest.length < 2^64) (data : layout keyOf h ptr rest) :
    loop code h cmp all.length key name.length (rest.length+1)
      (if rest.length = 0 then 138 else 48) ptr rest.length =
      some (answer (provider keyOf all name rest)) := by
  induction rest generalizing ptr with
  | nil => simp [loop, missing, provider, answer]
  | cons m rest ih =>
    obtain ⟨size, ⟨p, field, stored⟩, more⟩ := data
    simp only [length_cons] at len inside
    have access : (ptr+8) % 2^64 = ptr+8 := Nat.mod_eq_of_lt (by omega)
    have step : (ptr+208) % 2^64 = ptr+208 := Nat.mod_eq_of_lt (by omega)
    have dec : (rest.length+1+2^64-1) % 2^64 = rest.length := by omega
    have pos : (all.length+2^64-(rest.length+1)) % 2^64 =
        all.length-(rest.length+1) := by omega
    have later := ih (ptr+208) (by omega) (by omega) more
    rw [length_cons, if_neg (by omega), loop, provider]
    simp only [read, Option.bind_eq_bind, Option.some_bind, access, size, field,
      probed _ _ _ _ _ _ correct stored query, text_eq]
    by_cases same : keyOf m = name
    · simp only [same, if_true, found, Option.bind_eq_bind, Option.some_bind, pos]; rfl
    · simp only [if_neg same, again, Option.bind_eq_bind, Option.some_bind, dec, step, later, decide_eq_false same, cond_false]

theorem result (h : Heap) (cmp : Compare) (ptr key : Nat) (all : List I) (name : List Nat)
    (correct : compares h cmp) (query : bytes h key name)
    (inside : ptr + 208*all.length < 2^64) (data : layout keyOf h ptr all) :
    run code h cmp ptr all.length key name.length =
      some (answer (provider keyOf all name all)) := by
  simp only [run, start]
  exact scan keyOf h cmp ptr key all name correct query (by omega) all (by omega) inside data

end Lookup
