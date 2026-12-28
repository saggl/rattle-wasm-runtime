-- SPDX-License-Identifier: Apache-2.0
import EnterCode
import Indirect
import Resume

namespace Enter
open Invocation (Memory)
open Entry (Frame Instance)
open Cycle (Store)
open Batch (Address)
open Results (Buffer Resize)
open Resume (Layout Exit returned withStack)
open Evaluate (Block)

-- R9 and the first stack argument are the module and function indices.
-- Only the low byte of word 5 is live. An indirect call has already
-- popped the selector when the caller's operand count is copied.
structure Call where
  target : Nat
  result : Nat
  regs : Wrapper.Registers
  index : Nat
  frame : Fin 16 → Nat
  prev : Buffer

-- The store at RSP + 552 writes one byte. The other seven bytes of
-- that word are copied into the caller vector with the live flag.
def call (pad : BitVec 56) (sp base count : Nat) (b : Block) (n : Nat) (a : Address) : Call :=
  ⟨InstructionCode.entryOffset,sp+672,(base,count,sp+512,sp+400,b 19,a.1),a.2,
    fun i => if i = 5 then 256 * pad.toNat + b 5 % 256
      else if i = 12 then n else b (i.castLE (by decide)),
    CycleDispatch.callers b⟩

-- The two library calls allocate an empty argument vector and move
-- the operand suffix into it. Both vector headers are updated in place.
structure Vectors where
  capacity : Memory → Int → Nat → Memory × Buffer
  move : Memory → Int → Nat → Nat → Nat → Buffer → Buffer → Memory × Buffer × Buffer

def splitArgs (v : Vectors) (sp : Nat) (m : Memory) (b : Buffer) (i : Nat) :=
  let (next,dst) := v.capacity m EnterCode.capacityOffset (b.len-i)
  v.move next EnterCode.moveOffset (sp+256) i (sp+352) b dst

def savedWord (c : Call) (rest : Buffer) (i : Fin 16) :=
  match i.val with
    | 10 => rest.ptr | 11 => rest.cap | 12 => rest.len | _ => c.frame i

def saved (c : Call) (rest : Buffer) := List.ofFn (savedWord c rest)

def extend (resize : Resize) (slot : Nat) (m : Memory) (b : Buffer) :=
  if b.len = b.cap then
    let cap := max 4 ((2*b.len)%2^64)
    let (ptr,next) := resize m RequestCode.resizeOffset (slot,b.ptr,b.len,cap,128,8)
    ((next,⟨ptr,cap,b.len⟩) : Memory × Buffer)
  else (m,b)

def push (resize : Resize) (slot : Nat) (m : Memory) (b : Buffer) (xs : List Nat) : Memory × Buffer :=
  let (next,r) := extend resize slot m b
  let dst := (r.ptr+8*((16*b.len)%2^64))%2^64
  (⟨Relocate.writeWords next.raw dst xs⟩,{r with len := (b.len+1)%2^64})

def fresh (a : Address) (args : Buffer) (ret : Bool) (prev : Buffer) (ptr : Nat) : Block :=
  fun i => match i.val with
    | 16 => prev.ptr | 17 => prev.cap | 18 => prev.len
    | _ => Run.machine a.1 a.2 args ret ptr i

def values (c : Call) : Buffer := ⟨c.frame 10,c.frame 11,c.frame 12⟩

def dispatch (v : Vectors) (resize : Resize) (sp : Nat) (m : Memory) (c : Call)
    (a : Address) (ptr : Nat) (d : Run.Descriptor) : Option Exit := do
  let b := values c
  if b.len < d.1.2 then return (m,Resume.failed 2 ptr)
  let i := b.len - d.1.2
  guard (i ≤ b.len)
  let (next,rest,args) := splitArgs v sp m b i
  let some ret ← Run.checkArgs next d args.ptr args.len | return (next,Resume.failed 2 ptr)
  if c.prev.len ≥ 1023 then return (next,Resume.failed 0 ptr)
  let (after,r) := push resize (sp+352) next c.prev (saved c rest)
  return (after,fresh a args ret r ptr)

def run (v : Vectors) (resize : Resize) (limit rsp : Nat) (m : Memory) (c : Call) : Option Exit := do
  let (base,count,caller,prev,ptr,i) := c.regs
  guard (EnterCode.checked ∧ c.target = InstructionCode.entryOffset ∧ c.result = rsp+672 ∧
    caller = rsp+512 ∧ prev = rsp+400 ∧ limit+576 ≤ rsp ∧ rsp < 2^63)
  let a := (i,c.index)
  let some d := Indirect.lookup m base count a | return (m,Resume.failed 2 ptr)
  dispatch v resize (rsp-576) m c a ptr d

-- A resize preserves all earlier frames. A push only writes the
-- next 128 bytes, even when the allocator has moved the vector.
def retained (m : Memory) (b : Buffer) (next : Memory) (r : Buffer) :=
  ∀ i, i < 128*b.len → next.raw (r.ptr+i) = m.raw (b.ptr+i)

def capacity (resize : Resize) (slot : Nat) (m : Memory) (b : Buffer) :=
  b.len ≤ b.cap ∧ b.ptr+128*b.cap < 2^64 ∧
  (b.len = b.cap →
    let cap := max 4 (2*b.len)
    let (ptr,next) := resize m RequestCode.resizeOffset (slot,b.ptr,b.len,cap,128,8)
    ptr+128*cap < 2^64 ∧ retained m b next ⟨ptr,cap,b.len⟩)

def appended (resize : Resize) (slot : Nat) (m : Memory) (b : Buffer) (xs : List Nat)
    (after : Memory) (r : Buffer) :=
  let (next,allocated) := extend resize slot m b
  r = {allocated with len := b.len+1} ∧ r.len ≤ r.cap ∧ r.ptr+128*r.cap < 2^64 ∧
  retained m b after r ∧ Relocate.contains after.raw (r.ptr+128*b.len) xs ∧
  Relocate.unchanged after.raw next.raw (r.ptr+128*b.len) 0 128

theorem pushed (resize : Resize) (slot : Nat) (m : Memory) (b : Buffer) (xs : List Nat)
    (ready : capacity resize slot m b) (count : xs.length = 16) (fits : ∀ x ∈ xs, x < 2^64) :
    let (after,r) := push resize slot m b xs
    appended resize slot m b xs after r := by
  obtain ⟨len,room,grow⟩ := ready
  have space : let (next,r) := extend resize slot m b
               b.len < r.cap ∧ r.ptr+128*r.cap < 2^64 ∧ retained m b next r := by
    unfold extend
    by_cases full : b.len = b.cap
    · rw [if_pos full,Nat.mod_eq_of_lt (by omega : 2*b.len < 2^64)]
      exact ⟨by simp; omega,grow full⟩
    · rw [if_neg full]
      exact ⟨by omega,room,fun _ _ => rfl⟩
  simp only [push,appended]
  generalize extend resize slot m b = pair at space ⊢
  obtain ⟨next,r⟩ := pair
  obtain ⟨valid,bound,prev⟩ := space
  obtain ⟨written,other⟩ := Relocate.written next.raw (r.ptr+128*b.len) xs fits
  rw [count] at other
  simp only [Nat.mod_eq_of_lt (show 16*b.len < 2^64 by omega),
    show 8*(16*b.len) = 128*b.len by omega,Nat.mod_eq_of_lt (show r.ptr+128*b.len < 2^64 by omega),
    Nat.mod_eq_of_lt (show b.len+1 < 2^64 by omega)]
  refine ⟨trivial,valid,bound,?_,written,other⟩
  intro i hi
  exact (other (r.ptr+i) (Or.inl (by omega))).trans (prev i hi)

private theorem indexed (m : Memory) (p : Nat) (xs : List Nat)
    (data : Relocate.contains m.raw p xs) (i : Nat) (inside : i < xs.length) :
    m.word (p+8*i) = xs[i] := by
  induction xs generalizing p i with
  | nil => simp at inside
  | cons x xs ih =>
    cases i with
    | zero => exact data.1
    | succ i =>
      rw [show p+8*(i+1) = p+8+8*i by omega]
      exact ih (p+8) data.2 i (by simpa using inside)

-- The index calculation used by resume must address the same 16
-- words, including when a full caller vector moved during the push.
theorem reloaded (resize : Resize) (slot : Nat) (m : Memory) (c : Call) (rest : Buffer)
    (after : Memory) (r : Buffer)
    (data : appended resize slot m c.prev (saved c rest) after r) (i : Fin 16) :
    Resume.load after (r.ptr+8*(((r.len-1)*16)%2^64)) (i.castLE (by decide)) =
      savedWord c rest i := by
  obtain ⟨header,len,room,_,stored,_⟩ := data
  have count : r.len = c.prev.len+1 := by rw [header]
  have ok : i.val < 16 := i.isLt
  have word := indexed after _ _ stored i.val (by simp [saved])
  simp only [saved,List.getElem_ofFn] at word
  simp only [Resume.load,count,Nat.add_sub_cancel,Fin.coe_castLE,if_pos ok,
    Nat.mod_eq_of_lt (show c.prev.len*16 < 2^64 by omega),
    show 8*(c.prev.len*16) = 128*c.prev.len by omega,
    Nat.mod_eq_of_lt (show r.ptr+128*c.prev.len+8*i.val < 2^64 by omega)]
  exact word

theorem restoredFlag (resize : Resize) (slot : Nat) (m : Memory) (pad : BitVec 56)
    (sp base count : Nat) (b : Block) (n : Nat) (a : Address) (rest : Buffer)
    (after : Memory) (r : Buffer) (values prev : Buffer) (ptr : Nat)
    (data : appended resize slot m (CycleDispatch.callers b)
      (saved (call pad sp base count b n a) rest) after r) :
    let caller := Resume.load after (r.ptr+8*(((r.len-1)*16)%2^64))
    Resume.rebuild caller values prev ptr 5 % 256 = b 5 % 256 := by
  have flag := reloaded resize slot m (call pad sp base count b n a) rest after r data 5
  change Resume.load after _ 5 = 256 * pad.toNat + b 5 % 256 at flag
  change Resume.load after _ 5 % 256 = b 5 % 256
  rw [flag,Nat.mul_add_mod,Nat.mod_mod]

theorem initialized (a : Address) (args : Buffer) (ret : Bool) (prev : Buffer)
    (ptr : Nat) (m : Memory) (xs : List Nat) (data : Results.stored m args xs) :
    let b := fresh a args ret prev ptr
    CycleDispatch.Active m b (Run.initial a xs ret) ∧ CycleDispatch.callers b = prev ∧
    b 5 = ret.toNat ∧ b 19 = ptr := by
  refine ⟨⟨rfl,rfl,data,?_,rfl,?_⟩,rfl,rfl,rfl⟩
  · cases ret <;> rfl
  exact ⟨rfl,Nat.le_refl 0,by change (16:Nat) + 8*0 < 2^64; decide,fun i h => False.elim (Nat.not_lt_zero i h)⟩

private theorem words (m : Memory) (ptr : Nat) (xs : List Nat)
    (data : ∀ i (h : i < xs.length), m.word (ptr+8*i) = xs[i]) :
    ∃ vs, Arguments.words (Request.heap m) ptr vs ∧ vs.map BitVec.toNat = xs := by
  induction xs generalizing ptr with
  | nil => exact ⟨[],trivial,rfl⟩
  | cons x xs ih =>
    have first : m.word ptr = x := data 0 (by simp)
    obtain ⟨vs,ready,eq⟩ := ih (ptr+8) (by
      intro i h
      rw [show ptr+8+8*i = ptr+8*(i+1) by omega]
      exact data (i+1) (by simpa using h))
    have small : x < 2^64 := first ▸ Relocate.wordFits m.raw ptr
    refine ⟨BitVec.ofNat 64 x :: vs,⟨?_,ready⟩,?_⟩ <;>
      simp [Request.heap,first,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,eq]

private theorem accepted (m : Memory) (d : Run.Descriptor) (sig : Run.TypePair)
    (args : Buffer) (xs : List Nat) (data : Run.describes m d sig) (stored : Results.stored m args xs) :
    Run.checkArgs m d args.ptr args.len =
      some (if Arguments.accepts sig.1 xs then some (Run.flag sig.2) else none) := by
  obtain ⟨len,cap,room,items⟩ := stored
  obtain ⟨vs,input,rfl⟩ := words m args.ptr xs items
  rw [List.length_map] at len
  rw [len]
  exact Run.accepted m d args.ptr sig vs data input (by omega)

-- The vector library owns the split and possible relocation. The
-- machine layout must represent a new frame when its arguments and
-- saved caller are stored. No entry decision is assumed here.
structure Ready (l : Layout) (v : Vectors) (resize : Resize) (sp base : Nat)
    (m : Memory) (c : Call) (ptr : Nat) (all : List Instance) (f : Frame)
    (prev : List Frame) (s : Store) : Prop where
  layout : Run.layout m base all
  depth : c.prev.len = prev.length
  frame : ∀ i, c.frame i < 2^64
  split : ∀ a d sig, Indirect.lookup m base all.length a = some d → Run.describes m d sig →
    d.1.2 ≤ (values c).len →
    let i := (values c).len - d.1.2
    let (next,rest,args) := splitArgs v sp m (values c) i
    l.store next ptr s ∧ Run.describes next d sig ∧
    Results.stored next rest (f.2.2.2.2.1.take i) ∧
    Results.stored next args (f.2.2.2.2.1.drop i) ∧
    (Arguments.accepts sig.1 (f.2.2.2.2.1.drop i) = true → c.prev.len < 1023 →
      capacity resize (sp+352) next c.prev ∧
      ∀ after r, appended resize (sp+352) next c.prev (saved c rest) after r →
      l.active after (fresh a args (Run.flag sig.2) r ptr)
        (Run.initial a (f.2.2.2.2.1.drop i) (Run.flag sig.2),
          prev ++ [withStack f (f.2.2.2.2.1.take i)],s))

private theorem bounded (c : Call) (rest : Buffer) (xs : List Nat) (m : Memory)
    (data : Results.stored m rest xs) (frame : ∀ i, c.frame i < 2^64) :
    ∀ x ∈ saved c rest, x < 2^64 := by
  intro x hx
  obtain ⟨_,cap,room,_⟩ := data
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
  unfold saved at *
  rw [List.getElem_ofFn]
  unfold savedWord
  split <;> first | omega | apply frame

variable (l : Layout) (v : Vectors) (resize : Resize) (sp base : Nat)
  (m : Memory) (c : Call) (ptr : Nat) (all : List Instance) (f : Frame)
  (prev : List Frame) (s : Store)

private theorem checked (a : Address) (d : Run.Descriptor) (sig : Run.TypePair)
    (before : l.store m ptr s) (inputs : Results.stored m (values c) f.2.2.2.2.1)
    (ready : Ready l v resize sp base m c ptr all f prev s)
    (found : Indirect.lookup m base all.length a = some d) (data : Run.describes m d sig) :
    let xs := f.2.2.2.2.1
    let i := xs.length - sig.1.length
    let ret := Run.flag sig.2
    returned l (dispatch v resize sp m c a ptr d)
      (cond (Integer.leb sig.1.length xs.length && Arguments.accepts sig.1 (xs.drop i))
        (cond (Integer.leb 1023 prev.length) (.Failed .Exhausted s)
          (.Next (Run.initial a (xs.drop i) ret,prev ++ [withStack f (xs.take i)],s)))
        (.Failed .Unsupported s)) := by
  have top := inputs.1
  simp only [dispatch,top,data.2.1,Integer.leb]
  by_cases short : f.2.2.2.2.1.length < sig.1.length
  · rw [if_pos short,decide_eq_false (Nat.not_le.mpr short)]
    exact ⟨_,_,rfl,rfl,rfl,before⟩
  let i := f.2.2.2.2.1.length - sig.1.length
  have keep := ready.split a d sig found data (by rw [top,data.2.1]; omega)
  simp only [top,data.2.1] at keep
  rw [if_neg short,decide_eq_true (Nat.le_of_not_gt short)]
  simp only [guard,Nat.sub_le,if_true,pure_bind,Bool.true_and]
  generalize splitArgs v sp m (values c) i = out at keep ⊢
  obtain ⟨next,rest,args⟩ := out
  obtain ⟨live,preserve,stack,stored,mayPush⟩ := keep
  have check := accepted next d sig args _ preserve stored
  simp only [check,Option.bind_eq_bind,Option.some_bind]
  cases ok : Arguments.accepts sig.1 (f.2.2.2.2.1.drop i) with
  | false => exact ⟨_,_,rfl,rfl,rfl,live⟩
  | true =>
    simp only [ready.depth,if_true,cond_true]
    by_cases full : 1023 ≤ prev.length
    · rw [if_pos full,decide_eq_true full]
      exact ⟨_,_,rfl,rfl,rfl,live⟩
    rw [if_neg full,decide_eq_false full,cond_false]
    obtain ⟨space,layout⟩ := mayPush ok (by rw [ready.depth]; omega)
    have wrote := pushed resize (sp+352) next c.prev (saved c rest) space
      (by simp [saved]) (bounded _ _ _ _ stack ready.frame)
    exact ⟨_,_,rfl,layout _ _ wrote⟩

theorem result (limit rsp : Nat) (pad : BitVec 56) (b : Block) (n : Nat) (a : Address)
    (space : limit+576 ≤ rsp) (user : rsp < 2^63)
    (before : l.store m (b 19) s)
    (inputs : Results.stored m ⟨b 10,b 11,n⟩ f.2.2.2.2.1)
    (ready : Ready l v resize (rsp-576) base m (call pad rsp base all.length b n a) (b 19) all f prev s) :
    returned l (run v resize limit rsp m (call pad rsp base all.length b n a))
      (Guest.call_enter all f prev s a) := by
  have data := Indirect.found m base all a ready.layout
  simp only [run,call,guard,EnterCode.matched,space,user,and_self,if_true,pure_bind,
    Guest.call_enter,Batch.indexed]
  cases hit : all[a.1]? with
  | none =>
    simp only [hit,Option.none_bind] at data
    rw [data]
    exact ⟨_,_,rfl,rfl,rfl,before⟩
  | some owner =>
    simp only [hit,Option.some_bind] at data ⊢
    cases decl : owner.other.funcs[a.2]? with
    | none =>
      rw [decl] at data
      rw [data]
      exact ⟨_,_,rfl,rfl,rfl,before⟩
    | some item =>
      rw [decl] at data
      obtain ⟨d,present,sig⟩ := data
      rw [present]
      exact checked l v resize (rsp-576) base m _ _ all f prev s a d item.2 before inputs ready present sig

end Enter
