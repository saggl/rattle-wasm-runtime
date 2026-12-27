-- SPDX-License-Identifier: Apache-2.0
import Integer

namespace Native

-- The symbol's bytes in the executable segment. The build compares these
-- directly with wasm::integer::compare before running the native tests.
def code : List Nat :=
  [0x48, 0x3b, 0xf1, 0x41, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x41, 0x0f, 0x93,
   0xc0, 0x48, 0x3b, 0xd1, 0x41, 0xb9, 0x00, 0x00, 0x00, 0x00, 0x41, 0x0f,
   0x93, 0xc1, 0x45, 0x3b, 0xc1, 0x75, 0x0f, 0x48, 0x3b, 0xf2, 0x41, 0xb8,
   0x00, 0x00, 0x00, 0x00, 0x41, 0x0f, 0x92, 0xc0, 0xeb, 0x0d, 0x48, 0x3b,
   0xf1, 0x41, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x41, 0x0f, 0x93, 0xc0, 0x40,
   0x80, 0xff, 0x46, 0x75, 0x0f, 0x48, 0x3b, 0xf2, 0xb9, 0x00, 0x00, 0x00,
   0x00, 0x0f, 0x94, 0xc1, 0x48, 0x8b, 0xc1, 0xc3, 0x40, 0x80, 0xff, 0x47,
   0x75, 0x0f, 0x48, 0x3b, 0xf2, 0xb9, 0x00, 0x00, 0x00, 0x00, 0x0f, 0x95,
   0xc1, 0x48, 0x8b, 0xc1, 0xc3, 0x40, 0x80, 0xff, 0x48, 0x75, 0x04, 0x49,
   0x8b, 0xc0, 0xc3, 0x40, 0x80, 0xff, 0x49, 0x75, 0x0f, 0x48, 0x3b, 0xf2,
   0xb9, 0x00, 0x00, 0x00, 0x00, 0x0f, 0x92, 0xc1, 0x48, 0x8b, 0xc1, 0xc3,
   0x40, 0x80, 0xff, 0x4a, 0x75, 0x22, 0x45, 0x85, 0xc0, 0x75, 0x17, 0x48,
   0x3b, 0xf2, 0xb9, 0x00, 0x00, 0x00, 0x00, 0x0f, 0x95, 0xc1, 0x84, 0xc9,
   0xb9, 0x00, 0x00, 0x00, 0x00, 0x0f, 0x95, 0xc1, 0xeb, 0x02, 0x33, 0xc9,
   0x48, 0x8b, 0xc1, 0xc3, 0x40, 0x80, 0xff, 0x4b, 0x75, 0x0f, 0x48, 0x3b,
   0xf2, 0xb9, 0x00, 0x00, 0x00, 0x00, 0x0f, 0x97, 0xc1, 0x48, 0x8b, 0xc1,
   0xc3, 0x40, 0x80, 0xff, 0x4c, 0x75, 0x25, 0x45, 0x85, 0xc0, 0x75, 0x17,
   0x48, 0x3b, 0xf2, 0xb9, 0x00, 0x00, 0x00, 0x00, 0x0f, 0x94, 0xc1, 0x84,
   0xc9, 0xb9, 0x00, 0x00, 0x00, 0x00, 0x0f, 0x95, 0xc1, 0xeb, 0x05, 0xb9,
   0x01, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xc1, 0xc3, 0x40, 0x80, 0xff, 0x4d,
   0x75, 0x0f, 0x48, 0x3b, 0xf2, 0xb9, 0x00, 0x00, 0x00, 0x00, 0x0f, 0x96,
   0xc1, 0x48, 0x8b, 0xc1, 0xc3, 0x40, 0x80, 0xff, 0x4e, 0x75, 0x11, 0x45,
   0x85, 0xc0, 0x41, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x41, 0x0f, 0x94, 0xc0,
   0x49, 0x8b, 0xc0, 0xc3, 0x48, 0x3b, 0xf2, 0xbe, 0x00, 0x00, 0x00, 0x00,
   0x40, 0x0f, 0x93, 0xc6, 0x48, 0x8b, 0xc6, 0xc3]

-- Only the register slices and flags used by this leaf are observable.
-- Model unsigned register values by naturals, and narrow reads explicitly.
structure Regs where
  dil : Nat
  rsi : Nat
  rdx : Nat
  rcx : Nat
  r8 : Nat
  r9 : Nat
  rax : Nat
  cf : Bool
  zf : Bool

private def cmp (r : Regs) (a b : Nat) :=
  {r with cf := decide (a < b), zf := a == b}

private def test (r : Regs) (v : Nat) :=
  {r with cf := false, zf := v == 0}

private def low (v : Nat) (bit : Bool) :=
  bit.toNat + v / 256 * 256

-- Each row specifies one x86 encoding and its register effect. Operands
-- use Intel order. A write to a 32-bit register clears its upper half.
inductive Op where
  | cmpRSI_RCX | cmpRDX_RCX | cmpRSI_RDX | cmpR8D_R9D | cmpDIL (i : Nat)
  | testR8D | testCL | xorECX | zeroR8D | zeroR9D | movECX (i : Nat) | zeroESI
  | movRAX_RCX | movRAX_RSI | movRAX_R8 | setAE_R8B | setAE_R9B | setB_R8B | setE_R8B | setAE_SIL
  | setB_CL | setE_CL | setNE_CL | setBE_CL | setA_CL

def instruction : Op → List Nat × (Regs → Regs)
  | .cmpRSI_RCX => ([0x48, 0x3b, 0xf1], fun r => cmp r r.rsi r.rcx)
  | .cmpRDX_RCX => ([0x48, 0x3b, 0xd1], fun r => cmp r r.rdx r.rcx)
  | .cmpRSI_RDX => ([0x48, 0x3b, 0xf2], fun r => cmp r r.rsi r.rdx)
  | .cmpR8D_R9D => ([0x45, 0x3b, 0xc1], fun r => cmp r (r.r8 % 2^32) (r.r9 % 2^32))
  | .cmpDIL i => ([0x40, 0x80, 0xff, i], fun r => cmp r r.dil i)
  | .testR8D => ([0x45, 0x85, 0xc0], fun r => test r (r.r8 % 2^32))
  | .testCL => ([0x84, 0xc9], fun r => test r (r.rcx % 256))
  | .xorECX => ([0x33, 0xc9], fun r => {r with rcx := 0, cf := false, zf := true})
  | .zeroR8D => ([0x41, 0xb8, 0, 0, 0, 0], fun r => {r with r8 := 0})
  | .zeroR9D => ([0x41, 0xb9, 0, 0, 0, 0], fun r => {r with r9 := 0})
  | .movECX i => ([0xb9, i, 0, 0, 0], fun r => {r with rcx := i})
  | .zeroESI => ([0xbe, 0, 0, 0, 0], fun r => {r with rsi := 0})
  | .movRAX_RCX => ([0x48, 0x8b, 0xc1], fun r => {r with rax := r.rcx})
  | .movRAX_RSI => ([0x48, 0x8b, 0xc6], fun r => {r with rax := r.rsi})
  | .movRAX_R8 => ([0x49, 0x8b, 0xc0], fun r => {r with rax := r.r8})
  | .setAE_R8B => ([0x41, 0x0f, 0x93, 0xc0], fun r => {r with r8 := low r.r8 (!r.cf)})
  | .setAE_R9B => ([0x41, 0x0f, 0x93, 0xc1], fun r => {r with r9 := low r.r9 (!r.cf)})
  | .setB_R8B => ([0x41, 0x0f, 0x92, 0xc0], fun r => {r with r8 := low r.r8 r.cf})
  | .setE_R8B => ([0x41, 0x0f, 0x94, 0xc0], fun r => {r with r8 := low r.r8 r.zf})
  | .setAE_SIL => ([0x40, 0x0f, 0x93, 0xc6], fun r => {r with rsi := low r.rsi (!r.cf)})
  | .setB_CL => ([0x0f, 0x92, 0xc1], fun r => {r with rcx := low r.rcx r.cf})
  | .setE_CL => ([0x0f, 0x94, 0xc1], fun r => {r with rcx := low r.rcx r.zf})
  | .setNE_CL => ([0x0f, 0x95, 0xc1], fun r => {r with rcx := low r.rcx (!r.zf)})
  | .setBE_CL => ([0x0f, 0x96, 0xc1], fun r => {r with rcx := low r.rcx (r.cf || r.zf)})
  | .setA_CL => ([0x0f, 0x97, 0xc1], fun r => {r with rcx := low r.rcx (!r.cf && !r.zf)})

-- A step consumes the exact leading bytes. Forward short branches count
-- bytes from the end of the instruction. Observe RAX just before RET.
inductive Returns : List Nat → Regs → Nat → Prop where
  | ret : Returns (0xc3 :: rest) r r.rax
  | exec (i : Op) : Returns rest ((instruction i).2 r) v →
      Returns ((instruction i).1 ++ rest) r v
  | jne : d < 128 → Returns (cond r.zf rest (rest.drop d)) r v →
      Returns (0x75 :: d :: rest) r v
  | jmp : d < 128 → Returns (rest.drop d) r v → Returns (0xeb :: d :: rest) r v

private def bytes (ops : List Op) := ops.flatMap fun i => (instruction i).1
private def applyOps (ops : List Op) (r : Regs) := ops.foldl (fun s i => (instruction i).2 s) r

private theorem sequence (ops : List Op) (r : Regs) (rest : List Nat) (v : Nat) :
    Returns rest (applyOps ops r) v → Returns (bytes ops ++ rest) r v := by
  induction ops generalizing r with
  | nil => exact id
  | cons i ops ih =>
    simp only [bytes, List.flatMap_cons, List.append_assoc]
    exact fun h => Returns.exec i (ih _ h)

-- Use a structured disassembly as a certificate. A branch has two
-- returning arms. A join skips the other arm before a common suffix.
private inductive Block where
  | ret
  | seq (ops : List Op) (next : Block)
  | branch (yes no : Block)
  | join (yes no : List Op) (next : Block)

private def emit : Block → List Nat
  | .ret => [0xc3]
  | .seq ops next => bytes ops ++ emit next
  | .branch yes no => 0x75 :: (emit yes).length :: (emit yes ++ emit no)
  | .join yes no next => 0x75 :: ((bytes yes).length + 2) ::
      (bytes yes ++ 0xeb :: (bytes no).length :: (bytes no ++ emit next))

private def short : Block → Bool
  | .ret => true
  | .seq _ next => short next
  | .branch yes no => decide ((emit yes).length < 128) && short yes && short no
  | .join yes no next =>
      decide ((bytes yes).length + 2 < 128) && decide ((bytes no).length < 128) && short next

private def result : Block → Regs → Nat
  | .ret, r => r.rax
  | .seq ops next, r => result next (applyOps ops r)
  | .branch yes no, r => cond r.zf (result yes r) (result no r)
  | .join yes no next, r =>
      cond r.zf (result next (applyOps yes r)) (result next (applyOps no r))

private theorem sound (block : Block) (r : Regs) (rest : List Nat) (valid : short block = true) :
    Returns (emit block ++ rest) r (result block r) := by
  induction block generalizing r rest with
  | ret => exact .ret
  | seq ops next ih =>
    simp only [emit, result, List.append_assoc]
    exact sequence _ _ _ _ (ih _ _ valid)
  | branch yes no first second =>
    simp only [short, Bool.and_eq_true, decide_eq_true_eq] at valid
    simp only [emit, result, List.cons_append, List.append_assoc]
    apply Returns.jne valid.1.1
    cases flag : r.zf <;> simp only [flag, cond, List.drop_left]
    · exact second _ _ valid.2
    · exact first _ _ valid.1.2
  | join yes no next ih =>
    simp only [short, Bool.and_eq_true, decide_eq_true_eq] at valid
    simp only [emit, result, List.cons_append, List.append_assoc]
    apply Returns.jne valid.1.1
    cases flag : r.zf <;> simp only [flag, cond]
    · rw [← List.drop_drop, List.drop_left]
      exact sequence _ _ _ _ (ih _ _ valid.2)
    · apply sequence
      apply Returns.jmp valid.1.2
      rw [List.drop_left]
      exact ih _ _ valid.2

open Op
private def select (i : Nat) (yes no : Block) : Block :=
  .seq [cmpDIL i] (.branch yes no)

private def compare : Block :=
  .seq [cmpRSI_RCX, zeroR8D, setAE_R8B, cmpRDX_RCX, zeroR9D, setAE_R9B, cmpR8D_R9D] <|
  .join [cmpRSI_RDX, zeroR8D, setB_R8B] [cmpRSI_RCX, zeroR8D, setAE_R8B] <|
  select 70 (.seq [cmpRSI_RDX, movECX 0, setE_CL, movRAX_RCX] .ret) <|
  select 71 (.seq [cmpRSI_RDX, movECX 0, setNE_CL, movRAX_RCX] .ret) <|
  select 72 (.seq [movRAX_R8] .ret) <|
  select 73 (.seq [cmpRSI_RDX, movECX 0, setB_CL, movRAX_RCX] .ret) <|
  select 74 (.seq [testR8D] (.join [cmpRSI_RDX, movECX 0, setNE_CL, testCL, movECX 0, setNE_CL]
    [xorECX] (.seq [movRAX_RCX] .ret))) <|
  select 75 (.seq [cmpRSI_RDX, movECX 0, setA_CL, movRAX_RCX] .ret) <|
  select 76 (.seq [testR8D] (.join [cmpRSI_RDX, movECX 0, setE_CL, testCL, movECX 0, setNE_CL]
    [movECX 1] (.seq [movRAX_RCX] .ret))) <|
  select 77 (.seq [cmpRSI_RDX, movECX 0, setBE_CL, movRAX_RCX] .ret) <|
  select 78 (.seq [testR8D, zeroR8D, setE_R8B, movRAX_R8] .ret) <|
    .seq [cmpRSI_RDX, zeroESI, setAE_SIL, movRAX_RSI] .ret

set_option maxRecDepth 4096 in
private theorem encoded : emit compare = code := by rfl
private theorem fits : short compare = true := by decide

-- Evaluate the register effects symbolically. The first branch compares
-- the signs. All remaining branches select or combine predicates.
private theorem decoded (r : Regs) :
    result compare r = (Integer.compare r.dil r.rsi r.rdx r.rcx).toNat := by
  rcases r with ⟨op,x,y,s,r8,r9,rax,cf,zf⟩
  have unsigned (a b : Nat) : decide (a ≤ b) = !decide (b < a) := by
    rw [Bool.eq_iff_iff]; simp <;> omega
  have gt : (!decide (x < y) && !(x == y)) = decide (y < x) := by
    rw [Bool.eq_iff_iff]; simp <;> omega
  have le : (decide (x < y) || x == y) = decide (x ≤ y) := by
    rw [Bool.eq_iff_iff]; simp <;> omega
  have zero (b : Bool) : (b.toNat % 2^32 == 0) = !b := by cases b <;> rfl
  have nz (b : Bool) : (!(b.toNat % 256 == 0)).toNat = b.toNat := by cases b <;> rfl
  have eq (a b : Bool) : (a.toNat % 2^32 == b.toNat % 2^32) = (a == b) := by
    cases a <;> cases b <;> rfl
  have choose (b : Bool) (x y : Bool) :
      cond b x.toNat y.toNat = (cond b x y).toNat := by cases b <;> rfl
  have whenFalse (b e : Bool) :
      cond (!b) e.toNat 0 = (!b && e).toNat := by cases b <;> rfl
  have whenTrue (b e : Bool) :
      cond (!b) e.toNat 1 = (b || e).toNat := by cases b <;> rfl
  have inv (b : Bool) : cond b false true = !b := by cases b <;> rfl
  simp only [compare, select, result, applyOps, List.foldl_cons, List.foldl_nil,
    instruction, cmp, test, low, Nat.zero_div, Nat.zero_mul, Nat.add_zero]
  simp only [Integer.compare, Integer.eqb, Integer.leb, Integer.ltb,
    eq, zero, nz, gt, le, unsigned, whenFalse, whenTrue, choose, inv]
  cases hx : decide (x < s) <;> cases hy : decide (y < s) <;> simp [gt, le, unsigned]

set_option maxHeartbeats 1500000 in
private theorem distinct (i j : Op) (a b : List Nat)
    (same : (instruction i).1 ++ a = (instruction j).1 ++ b) : i = j ∧ a = b := by
  cases i <;> cases j <;> simp [instruction] at same ⊢ <;> exact same

theorem deterministic (first : Returns bs r v) (second : Returns bs r w) : v = w := by
  induction first generalizing w with
  | ret =>
    generalize h : (_ :: _) = bs at second
    cases second with
    | ret => rfl
    | exec j => cases j <;> simp [instruction] at h
    | _ => simp at h
  | exec i run ih =>
    generalize h : (instruction i).1 ++ _ = bs at second
    cases second with
    | exec j next =>
      obtain ⟨rfl, rfl⟩ := distinct _ _ _ _ h
      exact ih next
    | _ => cases i <;> simp [instruction] at h
  | jne _ run ih =>
    generalize h : (_ :: _) = bs at second
    cases second with
    | jne _ next => simp at h; obtain ⟨rfl, rfl⟩ := h; exact ih next
    | exec j => cases j <;> simp [instruction] at h
    | _ => simp at h
  | jmp _ run ih =>
    generalize h : (_ :: _) = bs at second
    cases second with
    | jmp _ next => simp at h; obtain ⟨rfl, rfl⟩ := h; exact ih next
    | exec j => cases j <;> simp [instruction] at h
    | _ => simp at h

private theorem comparison (r : Regs) (v : Nat) :
    Returns code r v ↔ (Integer.compare r.dil r.rsi r.rdx r.rcx).toNat = v := by
  have trace := sound compare r [] fits
  rw [encoded, List.append_nil, decoded] at trace
  exact ⟨deterministic trace, fun h => h ▸ trace⟩

-- The Rattle caller normalizes both widths to comparison codes 70–79.
-- DIL is the low byte of RDI. The two inputs are zero extended in RSI
-- and RDX, and RCX holds the sign threshold. Scratch registers are free.
def entry (r : Regs) (k : Nat) (x y : BitVec (n+1)) :=
  {r with dil := 70 + k, rsi := x.toNat, rdx := y.toNat, rcx := 2^n}

private theorem relation (r : Regs) (k : Nat) (x y : BitVec (n+1)) (bound : k < 10) (v : Nat) :
    Returns code (entry r k x y) v ↔ (Integer.relation k x y).toNat = v := by
  rw [comparison]
  simp only [entry, Integer.compared k x y bound]

theorem i32 (r : Regs) (k : Nat) (x y : BitVec 32) (bound : k < 10) (v : Nat) :
    Returns code (entry (n := 31) r k x y) v ↔
      Integer.binary_integer (70 + k) x.toNat y.toNat = some v := by
  rw [relation _ _ _ _ bound, Integer.relation32 _ _ _ bound]
  cases Integer.relation k x y <;> simp

theorem i64 (r : Regs) (k : Nat) (x y : BitVec 64) (bound : k < 10) (v : Nat) :
    Returns code (entry (n := 63) r k x y) v ↔
      Integer.binary_integer (81 + k) x.toNat y.toNat = some v := by
  rw [relation _ _ _ _ bound, Integer.relation64 _ _ _ bound]
  cases Integer.relation k x y <;> simp

#print axioms i32
#print axioms i64

end Native
