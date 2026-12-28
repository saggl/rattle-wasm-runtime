-- SPDX-License-Identifier: Apache-2.0
import Batch

namespace Resolution
open Invocation Batch
open Transfer (rel)

def addressOffset : Nat := 1215
def addressCode : List Nat :=
  [0x48, 0x8b, 0x44, 0x24, 0x10, 0x4c, 0x8b, 0x5c, 0x24, 0x70, 0x4a, 0x8b,
   0x4c, 0xd8, 0x78, 0x48, 0x8b, 0x44, 0x24, 0x10, 0x4c, 0x8b, 0x5c, 0x24,
   0x70, 0x4a, 0x8b, 0x94, 0xd8, 0x88, 0x00, 0x00, 0x00, 0x48, 0x3b, 0xea,
   0x73, 0x12, 0x48, 0x8b, 0xf5, 0x48, 0xc1, 0xe6, 0x01, 0x48, 0x8b, 0x3c,
   0xf1, 0x48, 0x8b, 0x4c, 0xf1, 0x08, 0xeb, 0x09, 0x48, 0x8b, 0xcd, 0x48,
   0x2b, 0xca, 0x49, 0x8b, 0xfd]

def callOffset : Nat := 1300
def callCode : List Nat :=
  [0x4c, 0x8b, 0x5c, 0x24, 0x38, 0x4c, 0x89, 0x9c, 0x24, 0x28, 0x01, 0x00,
   0x00, 0x4c, 0x8b, 0x5c, 0x24, 0x40, 0x4c, 0x89, 0x9c, 0x24, 0x30, 0x01,
   0x00, 0x00, 0x4c, 0x8b, 0x5c, 0x24, 0x48, 0x4c, 0x89, 0x9c, 0x24, 0x38,
   0x01, 0x00, 0x00, 0x48, 0x89, 0x1c, 0x24, 0x48, 0x8d, 0x84, 0x24, 0x28,
   0x01, 0x00, 0x00, 0x48, 0x89, 0x44, 0x24, 0x08, 0x48, 0x8b, 0x74, 0x24,
   0x18, 0x48, 0x8b, 0xd7, 0x48, 0x8b, 0x7c, 0x24, 0x10, 0xe8, 0x12, 0x77,
   0xff, 0xff, 0x48, 0x89, 0x54, 0x24, 0x78, 0x48, 0x89, 0xb4, 0x24, 0x80,
   0x00, 0x00, 0x00, 0x48, 0x8b, 0xe9, 0x48, 0x8b, 0xc8, 0x48, 0x89, 0x7c,
   0x24, 0x38, 0x4c, 0x89, 0x44, 0x24, 0x40, 0x4c, 0x89, 0x4c, 0x24, 0x48,
   0x83, 0xf9, 0x01, 0x0f, 0x85, 0xa2, 0x00, 0x00, 0x00]

def readOffset : Nat := 1988
def readCode : List Nat :=
  [0x48, 0x8b, 0x44, 0x24, 0x10, 0x4c, 0x8b, 0x5c, 0x24, 0x70, 0x4a, 0x8b,
   0x8c, 0xd8, 0x90, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x44, 0x24, 0x10, 0x4c,
   0x8b, 0x5c, 0x24, 0x70, 0x4a, 0x8b, 0x94, 0xd8, 0xa0, 0x00, 0x00, 0x00,
   0x48, 0x8b, 0x73, 0x20, 0x48, 0x8b, 0x7b, 0x30, 0x48, 0x3b, 0xea, 0x73,
   0x16, 0x48, 0xc1, 0xe5, 0x01, 0x48, 0x8b, 0x0c, 0xe9, 0x48, 0x3b, 0xcf,
   0x73, 0x09, 0x4c, 0x8b, 0x2c, 0xce, 0xe9, 0xa2, 0x00, 0x00, 0x00]

def runOffset : Int := -33680

private def base := [0x48,0x8b,0x44,0x24,16,0x4c,0x8b,0x5c,0x24,112,0x4a,0x8b]
private def copy (src dst : Nat) :=
  [0x4c,0x8b,0x5c,0x24,src,0x4c,0x89,0x9c,0x24,dst,1,0,0]

private def checked :=
  addressOffset = 1053+162 ∧ addressCode =
    base ++ [0x4c,0xd8,120] ++ base ++ [0x94,0xd8,136,0,0,0,
      0x48,0x3b,0xea,0x73,1271-1253,0x48,0x8b,0xf5,0x48,0xc1,0xe6,1,0x48,0x8b,0x3c,0xf1,
      0x48,0x8b,0x4c,0xf1,8,0xeb,Request.argumentsOffset-1271,
      0x48,0x8b,0xcd,0x48,0x2b,0xca,0x49,0x8b,0xfd] ∧
  addressOffset + addressCode.length = Request.argumentsOffset ∧
  callOffset = Request.argumentsOffset + Request.argumentsCode.length ∧ callOffset = 1300 ∧
  callCode = copy 56 40 ++ copy 64 48 ++ copy 72 56 ++
    [0x48,0x89,0x1c,0x24,0x48,0x8d,0x84,0x24,40,1,0,0,0x48,0x89,0x44,0x24,8,
     0x48,0x8b,0x74,0x24,24,0x48,0x8b,0xd7,0x48,0x8b,0x7c,0x24,16,0xe8] ++
    rel 1374 runOffset ++
    [0x48,0x89,0x54,0x24,120,0x48,0x89,0xb4,0x24,128,0,0,0,
     0x48,0x8b,0xe9,0x48,0x8b,0xc8,0x48,0x89,0x7c,0x24,56,
     0x4c,0x89,0x44,0x24,64,0x4c,0x89,0x4c,0x24,72,0x83,0xf9,1,0x0f,0x85] ++
    rel 1417 1579 ∧
  readOffset = 1826+162 ∧ readCode =
    base ++ [0x8c,0xd8,144,0,0,0] ++ base ++ [0x94,0xd8,160,0,0,0,
      0x48,0x8b,0x73,32,0x48,0x8b,0x7b,48,0x48,0x3b,0xea,0x73,2059-2037,
      0x48,0xc1,0xe5,1,0x48,0x8b,0x0c,0xe9,0x48,0x3b,0xcf,0x73,2059-2050,
      0x4c,0x8b,0x2c,0xce,0xe9] ++ rel 2059 2221

private instance : Decidable checked := by unfold checked; infer_instance
private theorem matched : checked := by decide

-- Pointer, capacity and length occupy three words. The reads
-- below use only the pointer and length. Global type and mutability
-- do not participate in resolving an exported value.
def vector (m : Memory) (pos stride : Nat) (xs : List α) (atSlot : Nat → α → Prop) :=
  m.word (pos+16) = xs.length ∧ m.word pos + stride*xs.length < 2^64 ∧
    ∀ i x, xs[i]? = some x → atSlot (m.word pos + stride*i) x

def functions (m : Memory) (pos : Nat) (xs : List Address) :=
  vector m (pos+120) 16 xs fun p a => m.word p = a.1 ∧ m.word (p+8) = a.2

def globals (m : Memory) (pos : Nat) (xs : List GlobalRef) :=
  vector m (pos+144) 16 xs fun p g => m.word p = g.1

def values (m : Memory) (ptr : Nat) (xs : List Nat) :=
  vector m (ptr+32) 8 xs fun p x => m.word p = x

private def address (m : Memory) (pos id index : Nat) : Address :=
  let ptr := m.word ((pos+120) % 2^64)
  let count := m.word ((pos+136) % 2^64)
  if index ≥ count then (id,index-count) else
  let slot := ptr + 8*((index*2) % 2^64)
  (m.word (slot % 2^64),m.word ((slot+8) % 2^64))

private def read (m : Memory) (pos store index : Nat) : Option Nat := do
  let refs := m.word ((pos+144) % 2^64)
  let n := m.word ((pos+160) % 2^64)
  let ptr := m.word ((store+32) % 2^64)
  let len := m.word ((store+48) % 2^64)
  if index ≥ n then none else
    let j := m.word ((refs + 8*((index*2) % 2^64)) % 2^64)
    if j ≥ len then none else some (m.word ((ptr+8*j) % 2^64))

private theorem function (m : Memory) (pos id index : Nat) (xs : List Address)
    (room : pos + 208 < 2^64) (data : functions m pos xs) :
    address m pos id index = func_addr id xs index := by
  obtain ⟨len,space,slots⟩ := data
  rw [show pos+120+16 = pos+136 by omega] at len
  simp only [address,func_addr,indexed,Nat.mod_eq_of_lt (show pos+120 < 2^64 by omega),
    Nat.mod_eq_of_lt (show pos+136 < 2^64 by omega),len]
  cases hit : xs[index]? with
  | none => rw [if_pos (List.getElem?_eq_none_iff.mp hit)]
  | some a =>
    have inside := (List.getElem?_eq_some_iff.mp hit).choose
    obtain ⟨owner,localId⟩ := slots _ _ hit
    simp only [if_neg (Nat.not_le.mpr inside),Nat.mod_eq_of_lt (show index*2 < 2^64 by omega),
      show 8*(index*2) = 16*index by omega,
      Nat.mod_eq_of_lt (show m.word (pos+120)+16*index < 2^64 by omega),
      Nat.mod_eq_of_lt (show m.word (pos+120)+16*index+8 < 2^64 by omega),owner,localId]

private theorem global (m : Memory) (pos store index : Nat) (refs : List GlobalRef) (xs : List Nat)
    (room : pos + 208 < 2^64) (box : store+112 < 2^64)
    (data : globals m pos refs) (words : values m store xs) :
    read m pos store index = read_global refs xs index := by
  obtain ⟨len,space,slots⟩ := data
  obtain ⟨size,bound,items⟩ := words
  rw [show pos+144+16 = pos+160 by omega] at len
  rw [show store+32+16 = store+48 by omega] at size
  simp only [read,read_global,indexed,Nat.mod_eq_of_lt (show pos+144 < 2^64 by omega),
    Nat.mod_eq_of_lt (show pos+160 < 2^64 by omega),
    Nat.mod_eq_of_lt (show store+32 < 2^64 by omega),
    Nat.mod_eq_of_lt (show store+48 < 2^64 by omega),len,size]
  cases hit : refs[index]? with
  | none => rw [if_pos (List.getElem?_eq_none_iff.mp hit)]
  | some g =>
    have inside := (List.getElem?_eq_some_iff.mp hit).choose
    simp only [if_neg (Nat.not_le.mpr inside),Nat.mod_eq_of_lt (show index*2 < 2^64 by omega),
      show 8*(index*2) = 16*index by omega,
      Nat.mod_eq_of_lt (show m.word (pos+144)+16*index < 2^64 by omega),slots _ _ hit]
    cases found : xs[g.1]? with
    | none => rw [if_pos (List.getElem?_eq_none_iff.mp found)]
    | some x =>
      have valid := (List.getElem?_eq_some_iff.mp found).choose
      rw [if_neg (Nat.not_le.mpr valid),
        Nat.mod_eq_of_lt (show m.word (store+32)+8*g.1 < 2^64 by omega),items _ _ found]

variable {I S : Type}

structure Layout (m : Memory) (f : Request.Frame) (ptr : Nat)
    (all : List (Instance I)) (s : Store S) (trapped : Bool) (xs : List Command.Request) : Prop where
  size : f.size = all.length
  room : f.instances + 208*f.size < 2^64
  names : Lookup.layout Instance.name (Request.heap m) f.instances all
  flag : f.failed % 256 = trapped.toNat
  count : f.count = xs.length
  items : itemsAt m f.items xs
  exports : Export.vectors m f (labels all)
  refs : ∀ i inst, all[i]? = some inst →
    let pos := f.instances + 208*i
    functions m pos inst.refs.functions ∧ globals m pos inst.refs.globals
  box : ptr+112 < 2^64
  data : values m ptr s.globals

-- At +1369 RDI and RSI hold the instance vector, RDX and RCX
-- the resolved address, and R8 and R9 the argument slice. RBX and
-- the address of the budget copy are passed on the stack.
abbrev Triple := Nat × Nat × Nat
structure Call where
  pc : Int
  regs : Wrapper.Registers
  stack : Nat × Nat
  fuel : Triple

inductive Work where
  | reject
  | push (r13 : Nat)
  | execute (args : Call)

def dispatch (m : Memory) (f : Request.Frame) (sp ptr : Nat) (fuel : Triple) :
    Option (Nat × Nat × Nat) → Option Work
  | none => some .reject
  | some (id,kind,index) => do
    let pos := f.instances + 8*((id*26) % 2^64)
    if kind = 0 then
      let (rdi,rcx) := address m pos id index
      let (r8,r9) ← Request.loadArgs m f.items (f.index*7)
      return .execute ⟨runOffset,(f.instances,f.size,rdi,rcx,r8,r9),(ptr,sp+296),fuel⟩
    else
      return match read m pos ptr index with
        | none => .reject
        | some x => .push x

def run (m : Memory) (f : Request.Frame) (sp ptr : Nat) (fuel : Triple) : Option Work := do
  guard checked
  dispatch m f sp ptr fuel (← Export.resolve m f)

def ready (m : Memory) (f : Request.Frame) (sp ptr : Nat) (fuel : Triple)
    (addr : Address) (args : List Nat) (c : Call) :=
  ∃ p vs, c = ⟨runOffset,(f.instances,f.size,addr.1,addr.2,p,args.length),(ptr,sp+296),fuel⟩ ∧
    p ≠ 0 ∧ p+8*args.length < 2^64 ∧ Arguments.words (Request.heap m) p vs ∧
    vs.map BitVec.toNat = args

def agrees (m : Memory) (f : Request.Frame) (sp ptr : Nat) (fuel : Triple) :
    Option Work → Option Task → Prop
  | some .reject, none => True
  | some (.push x), some (.value y) => x = y ∧ y < 2^64
  | some (.execute c), some (.call addr args) => ready m f sp ptr fuel addr args c
  | _, _ => False

private theorem valueFits (m : Memory) (ptr : Nat) (refs : List GlobalRef) (xs : List Nat)
    (index x : Nat) (data : values m ptr xs) (hit : read_global refs xs index = some x) :
    x < 2^64 := by
  simp only [read_global,indexed] at hit
  cases h : refs[index]? with
  | none => simp [h] at hit
  | some g =>
    simp only [h] at hit
    rw [← data.2.2 _ _ hit]
    apply Relocate.wordFits

set_option maxRecDepth 4096 in
theorem item (m : Memory) (f : Request.Frame) (sp ptr : Nat) (fuel : Triple)
    (all : List (Instance I)) (s : Store S) (trapped : Bool)
    (xs : List Command.Request) (q : Command.Request)
    (layout : Layout m f ptr all s trapped xs) (hit : xs[f.index]? = some q) :
    agrees m f sp ptr fuel (run m f sp ptr fuel)
      (operation all s q.2.1 (target all f.main trapped q)) := by
  obtain ⟨name,args,provider⟩ := q
  obtain ⟨size,room,names,flag,count,items,exports,refs,box,data⟩ := layout
  have found := Export.item Instance.name m f all trapped xs name args provider (labels all)
    size room names flag count items hit exports
  obtain ⟨_,_,_,payload⟩ := Request.item Instance.name m f all trapped xs name args provider
    size room names flag count items hit
  simp only [run,guard,matched,if_true,pure_bind,found,Option.bind_eq_bind,Option.some_bind,target,size]
  unfold Export.found
  cases Request.request_id Instance.name all f.main trapped provider with
  | none => exact True.intro
  | some i =>
    by_cases valid : i < all.length
    · have range : f.instances + 208*i + 208 < 2^64 := by omega
      have stride : 8*((i*26) % 2^64) = 208*i := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have inst := List.getElem?_eq_getElem valid
      obtain ⟨funcs,globs⟩ := refs _ _ inst
      cases args with
      | none =>
        cases h : Export.exported (labels all i) name 3 with
        | none => simp [guard,valid,h,operation,dispatch,agrees]
        | some index =>
          have g := global m _ _ index _ _ range box globs data
          cases v : read_global all[i].refs.globals s.globals index <;>
            simp [guard,valid,h,operation,dispatch,agrees,stride,g,v]
          exact valueFits m ptr _ _ _ _ data v
      | some args =>
        cases h : Export.exported (labels all i) name 0 with
        | none => simp [guard,valid,h,operation,dispatch,agrees]
        | some index =>
          have fn := function m _ i index _ range funcs
          obtain ⟨p,vs,loaded,nz,bound,words,equal⟩ := payload args rfl
          simp [guard,valid,h,operation,dispatch,agrees,stride,fn,loaded]
          exact ⟨p,vs,rfl,nz,bound,words,equal⟩
    · simp [guard,valid]
      exact True.intro

end Resolution
