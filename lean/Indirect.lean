-- SPDX-License-Identifier: Apache-2.0
import Guest
import Run
import Signature

namespace Indirect
open Invocation (Memory)
open Entry (Instance)
open Guest (Segment)
open Batch (Address)
-- R8D = 1 makes R9 and R10 live. A miss at any later segment
-- leaves those registers unchanged. Only the low 32 bits of the
-- selector and the segment offset participate in subtraction.
def segment (m : Memory) (p : Nat) (part : Segment) :=
  m.word p = part.1 ∧ Relocate.dword m.raw (p+8) = part.2.1 ∧
  Resolution.vector m (p+16) 16 part.2.2 (fun q a => m.word q = a.1 ∧ m.word (q+8) = a.2)

private def visit (m : Memory) (p table slot : Nat) (found : Option Address) :=
  let start := Relocate.dword m.raw ((p+8)%2^64)
  if m.word (p%2^64) ≠ table ∨ slot < start then found else
  let i := (slot-start)%2^32
  if i ≥ m.word ((p+32)%2^64) then found else
  let q := m.word ((p+16)%2^64) + 8*((i*2)%2^64)
  some (m.word (q%2^64),m.word ((q+8)%2^64))

private theorem visited (m : Memory) (p table slot : Nat) (part : Segment)
    (found : Option Address) (fits : p+40 < 2^64) (small : slot < 2^32)
    (data : segment m p part) :
    visit m p table slot found =
      cond (Integer.eqb part.1 table && Integer.leb part.2.1 slot &&
          Integer.ltb (slot-part.2.1) part.2.2.length)
        (Cycle.get_elem? part.2.2 (slot-part.2.1)) found := by
  obtain ⟨id,start,n,room,items⟩ := data
  rw [show p+16+16 = p+32 by omega] at n
  let i := slot-part.2.1
  simp only [visit,Nat.mod_eq_of_lt (show p < 2^64 by omega),
    Nat.mod_eq_of_lt (show p+8 < 2^64 by omega),Nat.mod_eq_of_lt (show p+16 < 2^64 by omega),
    Nat.mod_eq_of_lt (show p+32 < 2^64 by omega),start,id,n,
    Nat.mod_eq_of_lt (show slot-part.2.1 < 2^32 by omega),Integer.eqb,Integer.leb,
    Integer.ltb,Cycle.get_elem?,cond_eq_if,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  by_cases hit : part.1 = table ∧ part.2.1 ≤ slot ∧ i < part.2.2.length
  · have inside := hit.2.2
    have read := List.getElem?_eq_getElem inside
    obtain ⟨owner,idx⟩ := items _ _ read
    have ok : i*2 < 2^64 := by omega
    have base : m.word (p+16)+16*i+8 < 2^64 := by omega
    simp only [if_neg (show ¬(part.1 ≠ table ∨ slot < part.2.1) by omega),
      if_neg (Nat.not_le.mpr inside),if_pos (And.intro (And.intro hit.1 hit.2.1) inside),
      Nat.mod_eq_of_lt ok,show 8*(i*2) = 16*i by omega,Nat.mod_eq_of_lt base,
      Nat.mod_eq_of_lt (show m.word (p+16)+16*i < 2^64 by omega),owner,idx,read]
  · rw [if_neg (show ¬ ((part.1 = table ∧ part.2.1 ≤ slot) ∧ i < part.2.2.length) by omega)]
    split
    · rfl
    · rw [if_pos (show part.2.2.length ≤ i by omega)]

private def scan (m : Memory) (ptr table slot : Nat) : Nat → Nat → Option Address → Option Address
  | 0, _, found => found
  | left+1, cursor, found =>
    let p := ptr + 8*((cursor*5)%2^64)
    scan m ptr table slot left ((cursor+1)%2^64) (visit m p table slot found)

private theorem scanned (m : Memory) (ptr table slot : Nat) (parts : List Segment)
    (cursor : Nat) (found : Option Address) (small : slot < 2^32)
    (room : ptr + 40*(cursor+parts.length) < 2^64)
    (items : ∀ i part, parts[i]? = some part → segment m (ptr+40*(cursor+i)) part) :
    scan m ptr table slot parts.length cursor found =
      Guest.table_lookup parts table slot found := by
  induction parts generalizing cursor found with
  | nil => rfl
  | cons part rest ih =>
    rw [List.length_cons] at room
    have data := items 0 part (by simp)
    simp only [Nat.add_zero] at data
    rw [List.length_cons,scan,Nat.mod_eq_of_lt (show cursor*5 < 2^64 by omega),
      show 8*(cursor*5) = 40*cursor by omega,Nat.mod_eq_of_lt (show cursor+1 < 2^64 by omega),
      visited _ _ _ _ _ _ (by omega) small data, Guest.table_lookup]
    apply ih _ _ (by omega)
    intro i x h
    rw [show cursor+1+i = cursor+(i+1) by omega]
    exact items (i+1) x (by simpa using h)

open Run (TypePair Descriptor describes read)

-- R8 points to the four copied words. Each equality call sees the
-- corresponding descriptor pair at RSP + 16 or RSP + 32 in matches.
private def same (m : Memory) (limit sp : Nat) (a b : Descriptor) : Option Bool := do
  let ok ← Signature.run m.byte limit sp a.1.1 a.1.2 b.1.1 b.1.2
  if !ok then return false
  Signature.run m.byte limit sp a.2.1 a.2.2 b.2.1 b.2.2

private theorem sameResult (m : Memory) (limit sp : Nat) (a b : Descriptor) (x y : TypePair)
    (left : describes m a x) (right : describes m b y)
    (space : limit+24 ≤ sp) (user : sp < 2^63) :
    same m limit sp a b = some (Guest.list_eq x.1 y.1 && Guest.list_eq x.2 y.2) := by
  obtain ⟨args,n,rets,k⟩ := left
  obtain ⟨params,r,results,s⟩ := right
  simp only [same,n,k,r,s,Signature.result _ _ _ _ _ _ _ args params space user,
    Signature.result _ _ _ _ _ _ _ rets results space user,
    Option.bind_eq_bind,Option.some_bind,Guest.list_eq]
  cases (x.1 == y.1) <;> rfl

-- Both matches and enter read the two slice descriptors from the
-- same 40-byte declaration in the defining instance.
def lookup (m : Memory) (base count : Nat) (a : Address) : Option Descriptor := do
  if a.1 ≥ count then none
  let owner := base+8*((a.1*26)%2^64)
  if a.2 ≥ m.word ((owner+56)%2^64) then none
  let p := m.word ((owner+40)%2^64)+8*((a.2*5)%2^64)
  return read m (p+8)

section
attribute [local irreducible] Memory.word same
theorem found (m : Memory) (base : Nat) (all : List Instance) (a : Address)
    (layout : Run.layout m base all) :
    match all[a.1]?.bind (fun inst => inst.other.funcs[a.2]?) with
    | none => lookup m base all.length a = none
    | some decl => ∃ d, lookup m base all.length a = some d ∧ describes m d decl.2 := by
  obtain ⟨room,items⟩ := layout
  simp only [lookup]
  cases hit : all[a.1]? with
  | none => rw [if_pos (List.getElem?_eq_none_iff.mp hit)]; rfl
  | some owner =>
    have inside := (List.getElem?_eq_some_iff.mp hit).choose
    obtain ⟨len,fit,funcs⟩ := (items _ _ hit).1
    let pos := base+208*a.1
    change m.word (pos+56) = _ at len
    simp only [if_neg (Nat.not_le.mpr inside),Nat.mod_eq_of_lt (show a.1*26 < 2^64 by omega),
      show 8*(a.1*26) = 208*a.1 by omega,Nat.mod_eq_of_lt (show pos+56 < 2^64 by unfold pos; omega),
      Nat.mod_eq_of_lt (show pos+40 < 2^64 by unfold pos; omega),len]
    simp only [Option.some_bind]
    cases found : owner.other.funcs[a.2]? with
    | none => rw [if_pos (List.getElem?_eq_none_iff.mp found)]; rfl
    | some decl =>
      have valid := (List.getElem?_eq_some_iff.mp found).choose
      have actual := Run.declared _ _ _ (by omega) (funcs _ _ found)
      simp only [if_neg (Nat.not_le.mpr valid),Nat.mod_eq_of_lt (show a.2*5 < 2^64 by omega),
        show 8*(a.2*5) = 40*a.2 by omega]
      exact ⟨_,rfl,actual⟩

private def check (m : Memory) (limit sp base count : Nat) (a : Address) (d : Descriptor) :
    Option Bool := do
  guard (limit+64 ≤ sp ∧ sp < 2^63)
  let some actual := lookup m base count a | return false
  same m limit (sp-64) actual d

theorem matched (m : Memory) (limit sp base : Nat) (all : List Instance)
    (a : Address) (d : Descriptor) (sig : TypePair)
    (space : limit+88 ≤ sp) (user : sp < 2^63)
    (layout : Run.layout m base all) (expected : describes m d sig) :
    check m limit sp base all.length a d = some (Guest.matches_function all a sig) := by
  have data := found m base all a layout
  simp only [check,guard,show limit+64 ≤ sp by omega,user,and_self,if_true,pure_bind,
    Guest.matches_function,Batch.indexed]
  cases hit : all[a.1]? with
  | none => simp only [hit,Option.none_bind] at data; rw [data]; rfl
  | some owner =>
    simp only [hit,Option.some_bind] at data ⊢
    cases decl : owner.other.funcs[a.2]? with
    | none => rw [decl] at data; rw [data]; rfl
    | some item =>
      rw [decl] at data
      obtain ⟨v,present,actual⟩ := data
      rw [present]
      exact sameResult m limit (sp-64) _ _ _ _ actual expected (by omega) (by omega)
end

-- RDI, RSI, RDX, RCX, R8 and R9 carry instances, count, current
-- instance, segment pointer, length and type index. The seventh
-- argument supplies the selector. EAX = 1 returns RDX and RCX.
structure Call where
  target : Nat
  regs : Wrapper.Registers
  slot : Nat

def call (m : Memory) (base count pos ptr j slot : Nat) : Call :=
  ⟨InstructionCode.resolveOffset,
    (base,count,pos,m.word ((ptr+56)%2^64),m.word ((ptr+72)%2^64),j),slot%2^32⟩

private def select (m : Memory) (limit sp base count pos j : Nat) (a : Address) :
    Option (Option Address) := do
  if j ≥ m.word ((pos+32)%2^64) then return none
  let p := m.word ((pos+16)%2^64) + 8*((j*4)%2^64)
  let hit ← check m limit sp base count a (read m p)
  return cond hit (some a) none

def run (m : Memory) (limit sp : Nat) (c : Call) : Option (Option Address) := do
  let (base,count,pos,ptr,len,j) := c.regs
  guard (IndirectCode.checked ∧ c.target = InstructionCode.resolveOffset ∧
    limit+96 ≤ sp ∧ sp < 2^63)
  if Relocate.dword m.raw ((pos+180)%2^64) = 2 then return none
  guard (limit+40 ≤ sp-96)
  let tab := m.word ((pos+168)%2^64)
  let some a := scan m ptr tab (c.slot%2^32) len 0 none | return none
  select m limit (sp-96) base count pos (j%2^32) a

def table (m : Memory) (pos : Nat) (inst : Instance) :=
  match inst.refs.table with
  | none => Relocate.dword m.raw (pos+180) = 2
  | some t => Relocate.dword m.raw (pos+180) ≠ 2 ∧ m.word (pos+168) = t.1

structure Layout (m : Memory) (base pos ptr : Nat) (all : List Instance)
    (inst : Instance) (parts : List Segment) : Prop where
  room : pos+208 < 2^64
  box : ptr+112 < 2^64
  owner : Run.layout m base all
  binding : table m pos inst
  types : Resolution.vector m (pos+16) 32 inst.other.types (fun p => describes m (read m p))
  entries : Resolution.vector m (ptr+56) 40 parts (segment m)

section
attribute [local irreducible] Memory.word scan check
variable (m : Memory) (limit sp base pos ptr : Nat) (all : List Instance)
  (inst : Instance) (parts : List Segment)

private theorem selected (j : Nat) (a : Address) (space : limit+88 ≤ sp) (user : sp < 2^63)
    (room : pos+208 < 2^64) (owner : Run.layout m base all)
    (types : Resolution.vector m (pos+16) 32 inst.other.types (fun p => describes m (read m p))) :
    select m limit sp base all.length pos j a = some
      (match inst.other.types[j]? with
       | none => none
       | some sig => cond (Guest.matches_function all a sig) (some a) none) := by
  obtain ⟨len,fit,items⟩ := types
  change m.word (pos+32) = _ at len
  simp only [select,Nat.mod_eq_of_lt (show pos+32 < 2^64 by omega),len,
    Nat.mod_eq_of_lt (show pos+16 < 2^64 by omega)]
  cases hit : inst.other.types[j]? with
  | none => rw [if_pos (List.getElem?_eq_none_iff.mp hit)]; rfl
  | some sig =>
    have inside := (List.getElem?_eq_some_iff.mp hit).choose
    simp only [if_neg (Nat.not_le.mpr inside),Nat.mod_eq_of_lt (show j*4 < 2^64 by omega),
      show 8*(j*4) = 32*j by omega,matched m limit sp base all a _ _ space user owner (items _ _ hit),
      Option.bind_eq_bind,Option.some_bind]
    rfl

theorem result (j k : Nat) (small : j < 2^32) (space : limit+184 ≤ sp) (user : sp < 2^63)
    (data : Layout m base pos ptr all inst parts) :
    run m limit sp (call m base all.length pos ptr j k) =
      some (Guest.indirect all inst parts j (k%2^32)) := by
  obtain ⟨room,box,owner,binding,types,len,fit,items⟩ := data
  change m.word (ptr+72) = _ at len
  simp only [run,call,guard,IndirectCode.matched,show limit+96 ≤ sp by omega,
    show limit+40 ≤ sp-96 by omega,user,and_self,if_true,pure_bind,
    Nat.mod_eq_of_lt (show pos+180 < 2^64 by omega),Nat.mod_eq_of_lt (show pos+168 < 2^64 by omega),
    Nat.mod_eq_of_lt (show ptr+56 < 2^64 by omega),Nat.mod_eq_of_lt (show ptr+72 < 2^64 by omega),
    Nat.mod_mod,Nat.mod_eq_of_lt small,len,Guest.indirect]
  unfold table at binding
  cases t : inst.refs.table with
  | none =>
    rw [t] at binding
    rw [if_pos binding]
    rfl
  | some tab =>
    rw [t] at binding
    obtain ⟨tag,id⟩ := binding
    have lookup := scanned m (m.word (ptr+56)) tab.1 (k%2^32) parts 0 none
      (by omega) (by simpa using fit) (by simpa using items)
    simp only [if_neg tag,id,lookup,Cycle.get_elem?]
    cases hit : Guest.table_lookup parts tab.1 (k%2^32) none with
    | none => rfl
    | some a =>
      exact selected m limit (sp-96) base pos all inst j a
        (by omega) (by omega) room owner types
end

end Indirect
