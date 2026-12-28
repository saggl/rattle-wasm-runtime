-- SPDX-License-Identifier: Apache-2.0
import Load
import Constant

namespace Arguments
open Integer (eqb ltb)
open List (length)

-- Begin AnTT equations
def accepts : List Nat → List Nat → Bool
  | [], args => eqb (length args) 0
  | (_ :: _), [] => false
  | (t :: params), (x :: args) =>
    cond (eqb t 127 || eqb t 125) (ltb x (2 ^ 32)) true && accepts params args
-- End AnTT equations

-- wasm::execute::accepts. This leaf does not modify the stack before RET.
def code : List Nat :=
  [0x45, 0x33, 0xc0, 0x4d, 0x8b, 0xc8, 0x4c, 0x3b, 0xce, 0x73, 0x43, 0x4d,
   0x8d, 0x41, 0x01, 0x4c, 0x8b, 0xd2, 0x48, 0x85, 0xc9, 0x74, 0x0a, 0x49,
   0x8d, 0x52, 0x08, 0x48, 0x8d, 0x49, 0xff, 0xeb, 0x03, 0x33, 0xc0, 0xc3,
   0x46, 0x0f, 0xb6, 0x0c, 0x0f, 0x41, 0x83, 0xf9, 0x7f, 0x74, 0x06, 0x41,
   0x83, 0xf9, 0x7d, 0x75, 0x11, 0x4d, 0x8b, 0x12, 0x41, 0xbb, 0xff, 0xff,
   0xff, 0xff, 0x4d, 0x3b, 0xd3, 0x76, 0x03, 0x33, 0xc0, 0xc3, 0x4d, 0x8b,
   0xc8, 0x4c, 0x3b, 0xce, 0x72, 0xbd, 0x48, 0x85, 0xc9, 0xb9, 0x00, 0x00,
   0x00, 0x00, 0x0f, 0x94, 0xc1, 0x48, 0x8b, 0xc1, 0xc3]

private inductive Block where
  | start (more done : Nat)
  | next (empty someArgs : Nat)
  | advance (tag : Nat)
  | reject
  | tag (kind narrow other : Nat)
  | second (kind narrow wide : Nat)
  | check (good bad : Nat)
  | again (more done : Nat)
  | finish
  deriving DecidableEq

private def forward (next d : Nat) (k : Nat → Block) :=
  if d < 128 then some (k (next+d)) else none

private def fetch (bs : List Nat) (pc : Nat) : Option Block :=
  match bs.drop pc with
  -- XOR R8D,R8D; MOV R9,R8; CMP R9,RSI; JAE.
  | 0x45 :: 0x33 :: 0xc0 :: 0x4d :: 0x8b :: 0xc8 :: 0x4c :: 0x3b :: 0xce :: 0x73 :: d :: _ =>
      forward (pc+11) d (.start (pc+11))
  -- LEA R8,[R9+1]; MOV R10,RDX; TEST RCX,RCX; JE.
  | 0x4d :: 0x8d :: 0x41 :: 1 :: 0x4c :: 0x8b :: 0xd2 :: 0x48 :: 0x85 :: 0xc9 :: 0x74 :: d :: _ =>
      forward (pc+12) d fun t => .next t (pc+12)
  | 0x49 :: 0x8d :: 0x52 :: 8 :: 0x48 :: 0x8d :: 0x49 :: 255 :: 0xeb :: d :: _ =>
      forward (pc+10) d .advance
  | 0x33 :: 0xc0 :: 0xc3 :: _ => some .reject
  -- MOVZX R9D,byte [RDI+R9]; CMP R9D,imm8; JE.
  | 0x46 :: 0x0f :: 0xb6 :: 0x0c :: 0x0f :: 0x41 :: 0x83 :: 0xf9 :: k :: 0x74 :: d :: _ =>
      if k < 128 then forward (pc+11) d fun t => .tag k t (pc+11) else none
  | 0x41 :: 0x83 :: 0xf9 :: k :: 0x75 :: d :: _ =>
      if k < 128 then forward (pc+6) d (.second k (pc+6)) else none
  -- MOV R10,[R10]; MOV R11D,0xffffffff; CMP R10,R11; JBE.
  | 0x4d :: 0x8b :: 0x12 :: 0x41 :: 0xbb :: 255 :: 255 :: 255 :: 255 ::
    0x4d :: 0x3b :: 0xd3 :: 0x76 :: d :: _ => forward (pc+14) d fun t => .check t (pc+14)
  -- MOV R9,R8; CMP R9,RSI; JB (backward).
  | 0x4d :: 0x8b :: 0xc8 :: 0x4c :: 0x3b :: 0xce :: 0x72 :: d :: _ =>
      if d ≥ 128 ∧ 256 ≤ pc+8+d then some (.again (pc+8+d-256) (pc+8)) else none
  -- TEST RCX,RCX; MOV ECX,0; SETE CL; MOV RAX,RCX; RET.
  | 0x48 :: 0x85 :: 0xc9 :: 0xb9 :: 0 :: 0 :: 0 :: 0 ::
    0x0f :: 0x94 :: 0xc1 :: 0x48 :: 0x8b :: 0xc1 :: 0xc3 :: _ => some .finish
  | _ => none

set_option maxRecDepth 4096
private theorem start : fetch code 0 = some (.start 11 78) := by decide
private theorem next : fetch code 11 = some (.next 33 23) := by decide
private theorem advance : fetch code 23 = some (.advance 36) := by decide
private theorem missing : fetch code 33 = some .reject := by decide
private theorem tag : fetch code 36 = some (.tag 127 53 47) := by decide
private theorem second : fetch code 47 = some (.second 125 53 70) := by decide
private theorem check : fetch code 53 = some (.check 70 67) := by decide
private theorem large : fetch code 67 = some .reject := by decide
private theorem again : fetch code 70 = some (.again 11 78) := by decide
private theorem finish : fetch code 78 = some .finish := by decide

open Load (Heap Read)

-- Consume one type byte and only inspect the argument if its type
-- requires the narrower representation. Return the next PC and reads.
private def probe (bs : List Nat) (h : Heap) (pc ptr arg : Nat) :
    Option (Nat × List Read) := do
  let some (.tag k narrow other) := fetch bs pc | none
  let tag ← h.byte ptr
  let action ← if tag.toNat = k then pure (Sum.inl narrow) else do
    let some (.second k narrow wide) := fetch bs other | none
    pure (if tag.toNat = k then Sum.inl narrow else Sum.inr wide)
  match action with
  | .inr wide => return (wide, [(ptr,1)])
  | .inl check =>
    let some (.check ok bad) := fetch bs check | none
    let x ← h.word arg
    return (if x ≤ 0xffffffff then ok else bad, [(ptr,1), (arg,8)])

private def narrow (t : Nat) := eqb t 127 || eqb t 125
private def fits (t x : Nat) := cond (narrow t) (ltb x (2^32)) true
private def fields (ptr arg t : Nat) : List Read :=
  if narrow t then [(ptr,1), (arg,8)] else [(ptr,1)]

private theorem read (h : Heap) (ptr arg : Nat) (t : BitVec 8) (x : BitVec 64)
    (param : h.byte ptr = some t) (word : h.word arg = some x.toNat) :
    probe code h 36 ptr arg = some (if fits t.toNat x.toNat then 70 else 67, fields ptr arg t.toNat) := by
  have cmp : x.toNat ≤ 4294967295 ↔ x.toNat < 2^32 := by omega
  by_cases a : t.toNat = 127
  · simp [probe, tag, param, a, check, word, fields, fits, narrow, eqb, ltb, cmp]
  by_cases b : t.toNat = 125
  · simp [probe, tag, param, b, second, check, word, fields, fits, narrow, eqb, ltb, cmp]
  · simp [probe, tag, param, a, b, second, fields, fits, narrow, eqb]

-- RCX counts remaining arguments. R9 indexes the original tag vector.
-- The loop may return before consuming either slice.
private def loop (bs : List Nat) (h : Heap) (rdi rsi : Nat) :
    Nat → Nat → Nat → Nat → Nat → Option (Nat × List Read)
  | 0, _, _, _, _ => none
  | fuel+1, pc, r9, rdx, rcx => do
    match ← fetch bs pc with
    | .finish => return (if rcx = 0 then 1 else 0, [])
    | .next empty more =>
      let r8 := (r9+1) % 2^64
      if rcx = 0 then
        let some .reject := fetch bs empty | none
        return (0, [])
      let some (.advance next) := fetch bs more | none
      let (target, reads) ← probe bs h next ((rdi+r9) % 2^64) rdx
      match ← fetch bs target with
      | .reject => return (0, reads)
      | .again body done =>
        let (rax, rest) ← loop bs h rdi rsi fuel (if r8 < rsi then body else done)
          r8 ((rdx+8) % 2^64) (rcx-1)
        return (rax, reads ++ rest)
      | _ => none
    | _ => none

def run (bs : List Nat) (h : Heap) (params count args len : Nat) := do
  let some (.start more done) := fetch bs 0 | none
  loop bs h params count (count+1) (if 0 < count then more else done) 0 args len

def words (h : Heap) (ptr : Nat) : List (BitVec 64) → Prop
  | [] => True
  | x::xs => h.word ptr = some x.toNat ∧ words h (ptr+8) xs

def reads (ptr arg : Nat) : List (BitVec 8) → List (BitVec 64) → List Read
  | [], _ | _, [] => []
  | t::ts, x::xs => fields ptr arg t.toNat ++
      (if fits t.toNat x.toNat then reads (ptr+1) (arg+8) ts xs else [])

private theorem scan (h : Heap) (ptr count i arg : Nat)
    (ts : List (BitVec 8)) (xs : List (BitVec 64))
    (lengths : i + ts.length = count) (params : Constant.slice h.byte (ptr+i) ts) (args : words h arg xs)
    (table : ptr + count < 2^64) (vector : arg + 8*xs.length < 2^64) :
    loop code h ptr count (ts.length+1) (if i < count then 11 else 78) i arg xs.length =
      some ((accepts (ts.map BitVec.toNat) (xs.map BitVec.toNat)).toNat, reads (ptr+i) arg ts xs) := by
  induction ts generalizing i arg xs with
  | nil =>
    simp at lengths
    subst i
    cases xs <;> simp [loop, finish, accepts, eqb, reads]
  | cons t ts ih =>
    simp only [List.length_cons] at lengths
    have inside : i < count := by omega
    cases xs with
    | nil => simp [loop, next, inside, missing, accepts, reads]
    | cons x xs =>
      obtain ⟨byte, params⟩ := params
      obtain ⟨word, args⟩ := args
      simp only [List.length_cons] at vector
      have slot : (ptr+i) % 2^64 = ptr+i := Nat.mod_eq_of_lt (by omega)
      have nextIndex : (i+1) % 2^64 = i+1 := Nat.mod_eq_of_lt (by omega)
      have nextArg : (arg+8) % 2^64 = arg+8 := Nat.mod_eq_of_lt (by omega)
      rw [Nat.add_assoc] at params
      have tail := ih (i+1) (arg+8) xs (by omega) params args (by omega)
      have test : accepts (t.toNat :: ts.map BitVec.toNat) (x.toNat :: xs.map BitVec.toNat) =
        (fits t.toNat x.toNat && accepts (ts.map BitVec.toNat) (xs.map BitVec.toNat)) := rfl
      rw [List.length_cons, if_pos inside, loop]
      simp only [List.length_cons, next, advance, Nat.succ_ne_zero,
        if_false, Option.bind_eq_bind, Option.some_bind, slot, read h _ _ t x byte word,
        List.map_cons, test, reads, nextIndex, nextArg]
      cases ok : fits t.toNat x.toNat <;>
        simp [large, again, tail, Nat.add_assoc]

theorem result (h : Heap) (ptr arg : Nat) (ts : List (BitVec 8)) (xs : List (BitVec 64))
    (params : Constant.slice h.byte ptr ts) (args : words h arg xs)
    (table : ptr + ts.length < 2^64) (vector : arg + 8*xs.length < 2^64) :
    run code h ptr ts.length arg xs.length =
      some ((accepts (ts.map BitVec.toNat) (xs.map BitVec.toNat)).toNat, reads ptr arg ts xs) := by
  simp only [run, start]
  exact scan h ptr ts.length 0 arg ts xs (by simp) params args table vector

theorem within (ts : List (BitVec 8)) (xs : List (BitVec 64)) (ptr arg : Nat) (r : Read)
    (access : r ∈ reads ptr arg ts xs) :
    (r.2 = 1 ∧ ptr ≤ r.1 ∧ r.1 < ptr + ts.length) ∨
    (r.2 = 8 ∧ arg ≤ r.1 ∧ r.1 + 8 ≤ arg + 8*xs.length) := by
  induction ts generalizing xs ptr arg with
  | nil => simp [reads] at access
  | cons t ts ih =>
    cases xs with
    | nil => simp [reads] at access
    | cons x xs =>
      simp only [reads, List.mem_append] at access
      simp only [List.length_cons]
      rcases access with now | later
      · unfold fields at now
        split at now
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at now
          rcases now with rfl | rfl
          · left; simp
          · right; simp; omega
        · simp only [List.mem_singleton] at now
          subst r
          simp
      · split at later
        · have rest := ih xs (ptr+1) (arg+8) later
          omega
        · simp at later

end Arguments
