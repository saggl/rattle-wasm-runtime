-- SPDX-License-Identifier: Apache-2.0
import Cycle
import CycleCode

namespace CycleDispatch
open Invocation (Memory)
open Entry (Frame Instance)
open Evaluate (Block)
open Cycle (Task Item pc)

-- The opcode occupies only the low byte of the first word. The
-- second and third words are a borrowed slice, including for no immediate.
structure Record where
  op : Nat
  data : Nat
  len : Nat

def record (m : Memory) (p : Nat) : Record :=
  ⟨m.word (p % 2^64),m.word ((p+8) % 2^64),m.word ((p+16) % 2^64)⟩

def itemAt (m : Memory) (r : Record) (item : Item) :=
  r.op % 256 = item.1 ∧ r.len = item.2.length ∧ Compare.bytes m.byte r.data item.2

def stream (m : Memory) (ptr count : Nat) (code : List Item) :=
  count = code.length ∧ ptr + 24*code.length < 2^64 ∧
  ∀ i x, code[i]? = some x → itemAt m (record m (ptr+24*i)) x

def codeAt (m : Memory) (p : Nat) : Entry.Implementation → Prop
  | .Input xs => m.word (p+64) % 2^32 = 1 ∧ m.word (p+80) = xs.length ∧
    Compare.bytes m.byte (m.word (p+72)) xs
  | .Output => m.word (p+64) % 2^32 = 2
  | .Wasm xs => m.word (p+64) % 2^32 = 0 ∧
    Resolution.vector m (p+72) 48 xs (fun q body =>
      stream m (m.word (q+24)) (m.word (q+40)) body.2)

def layout (m : Memory) (base : Nat) (all : List Instance) :=
  base + 208*all.length < 2^64 ∧
  ∀ i inst, all[i]? = some inst → codeAt m (base+208*i) inst.other.code

def arguments (b : Block) : Results.Buffer := ⟨b 2,b 3,b 4⟩
def operands (b : Block) : Results.Buffer := ⟨b 10,b 11,b 12⟩
def callers (b : Block) : Results.Buffer := ⟨b 16,b 17,b 18⟩

structure Active (m : Memory) (b : Block) (f : Frame) : Prop where
  instanceId : b 0 = f.1.1
  functionId : b 1 = f.1.2
  args : Results.stored m (arguments b) f.2.1
  returns : b 5 % 256 = f.2.2.1.toNat
  counter : b 6 = pc f
  stack : Results.stored m (operands b) f.2.2.2.2.1

def advance (b : Block) : Block :=
  fun i => if i = 6 then (b 6+1) % 2^64 else b i

inductive Work where
  | fail (tag : Nat)
  | read (byte : Nat)
  | emit (word : Nat)
  | leave
  | execute (pos ptr count : Nat) (item : Record) (next : Block)

def wasm (m : Memory) (b : Block) (pos : Nat) : Work :=
  let table := m.word ((pos+72) % 2^64)
  if b 1 ≥ m.word ((pos+88) % 2^64) then .fail 2 else
  let body := table + 8*((b 1*6) % 2^64)
  let n := m.word ((body+40) % 2^64)
  if b 6 < n then
    let ptr := m.word ((body+24) % 2^64)
    .execute pos ptr n (record m (ptr+8*((b 6*3) % 2^64))) (advance b)
  else .leave

def choose (m : Memory) (b : Block) (base count : Nat) : Work :=
  if b 0 ≥ count then .fail 2 else
  let pos := base+8*((b 0*26) % 2^64)
  let tag := m.word ((pos+64) % 2^64) % 2^32
  if tag = 0 then wasm m b pos else
  if b 1 ≠ 0 then .fail 2 else
  if 0 < b 4 then
    let x := m.word (b 2)
    if tag = 2 then .emit x else
    if x < m.word ((pos+80) % 2^64) then
      .read (m.raw ((m.word ((pos+72) % 2^64)+x) % 2^64)).toNat
    else .fail 1
  else .fail 2

def agrees (m : Memory) (base : Nat) (b : Block) (f : Frame) (all : List Instance) :
    Work → Task → Prop
  | .fail tag, .fail fault => tag = Invoke.faultByte fault
  | .read x, .read y => x = y ∧ x < 256
  | .emit x, .emit y => x = y ∧ x < 2^64
  | .leave, .leave => True
  | .execute pos ptr n r next, .execute inst code item =>
    all[f.1.1]? = some inst ∧ pos = base+208*f.1.1 ∧ stream m ptr n code ∧
    itemAt m r item ∧ next = advance b ∧ Active m next (Cycle.pending f)
  | _, _ => False

private theorem next (m : Memory) (b : Block) (f : Frame) (ok : Active m b f)
    (room : pc f + 1 < 2^64) : Active m (advance b) (Cycle.pending f) := by
  refine ⟨ok.instanceId,ok.functionId,ok.args,ok.returns,?_,ok.stack⟩
  change (b 6+1) % 2^64 = pc f+1
  rw [ok.counter,Nat.mod_eq_of_lt room]

private theorem atByte (m : Memory) (p i : Nat) (xs : List (BitVec 8))
    (ok : Constant.slice m.byte p xs) (hi : i < xs.length) :
    m.raw (p+i) = xs[i] := by
  induction xs generalizing p i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => exact Option.some.inj ok.1
    | succ i =>
      rw [List.getElem_cons_succ,show p+i.succ = p+1+i by omega]
      exact ih _ _ ok.2 (by simpa using hi)

attribute [local irreducible] Invocation.Memory.word
set_option maxHeartbeats 600000

private theorem body (m : Memory) (b : Block) (base : Nat) (all : List Instance)
    (f : Frame) (inst : Instance) (xs : List Entry.Body)
    (ok : Active m b f) (found : all[f.1.1]? = some inst)
    (room : base+208*f.1.1+208 < 2^64)
    (data : codeAt m (base+208*f.1.1) (.Wasm xs)) :
    agrees m base b f all (wasm m b (base+208*f.1.1))
      (match xs[f.1.2]? with
       | none => .fail .Unsupported
       | some fn => match fn.2[pc f]? with
         | none => .leave
         | some x => .execute inst fn.2 x) := by
  let pos := base+208*f.1.1
  obtain ⟨_,len,space,slots⟩ := data
  rw [show base+208*f.1.1+72+16 = pos+88 by unfold pos; omega] at len
  change pos+208 < 2^64 at room
  simp only [wasm,← show pos = base+208*f.1.1 from rfl,ok.functionId,ok.counter,
    Nat.mod_eq_of_lt (show pos+72 < 2^64 by omega),Nat.mod_eq_of_lt (show pos+88 < 2^64 by omega),len]
  cases hit : xs[f.1.2]? with
  | none => rw [if_pos (List.getElem?_eq_none_iff.mp hit)]; rfl
  | some fn =>
    have inside := (List.getElem?_eq_some_iff.mp hit).choose
    change m.word (pos+72) + 48*xs.length < 2^64 at space
    let q := m.word (pos+72)+48*f.1.2
    have fits : q+48 < 2^64 := by unfold q; omega
    have saved : stream m (m.word (q+24)) (m.word (q+40)) fn.2 := slots _ _ hit
    simp only [if_neg (Nat.not_le.mpr inside),← show q = m.word (pos+72)+48*f.1.2 from rfl,
      Nat.mod_eq_of_lt (show f.1.2*6 < 2^64 by omega),
      show 8*(f.1.2*6) = 48*f.1.2 by omega,
      Nat.mod_eq_of_lt (show q+40 < 2^64 by omega),Nat.mod_eq_of_lt (show q+24 < 2^64 by omega),saved.1]
    cases atPC : fn.2[pc f]? with
    | none => rw [if_neg (Nat.not_lt.mpr (List.getElem?_eq_none_iff.mp atPC))]; trivial
    | some x =>
      have valid := (List.getElem?_eq_some_iff.mp atPC).choose
      have bound := saved.2.1
      rw [if_pos valid,Nat.mod_eq_of_lt (show pc f * 3 < 2^64 by omega),
        show 8*(pc f * 3) = 24*pc f by omega]
      exact ⟨found,rfl,by rw [← saved.1]; exact saved,saved.2.2 _ _ atPC,rfl,next m b f ok (by omega)⟩

private theorem input (m : Memory) (base : Nat) (b : Block) (f : Frame)
    (all : List Instance) (ptr off : Nat) (xs : List Nat) (bytes : Compare.bytes m.byte ptr xs) :
    agrees m base b f all
      (if off < xs.length then .read (m.raw ((ptr+off) % 2^64)).toNat else .fail 1)
      (match xs[off]? with | none => .fail .Trap | some x => .read x) := by
  obtain ⟨space,bs,data,rfl⟩ := bytes
  by_cases inside : off < bs.length
  · have hi : off < (bs.map BitVec.toNat).length := by simpa using inside
    rw [if_pos hi,List.getElem?_eq_getElem hi,List.getElem_map,
      Nat.mod_eq_of_lt (by omega : ptr+off < 2^64),atByte m _ _ _ data inside]
    exact ⟨rfl,bs[off].isLt⟩
  · have done : (bs.map BitVec.toNat).length ≤ off := by simpa using Nat.le_of_not_gt inside
    rw [if_neg (Nat.not_lt.mpr done),List.getElem?_eq_none done]
    rfl

theorem selected (m : Memory) (base : Nat) (b : Block) (f : Frame)
    (all : List Instance) (data : layout m base all) (ok : Active m b f) :
    agrees m base b f all (choose m b base all.length) (Cycle.select all f) := by
  simp only [choose,Cycle.select,ok.instanceId]
  cases hit : all[f.1.1]? with
  | none => rw [if_pos (List.getElem?_eq_none_iff.mp hit)]; rfl
  | some inst =>
    have inside := (List.getElem?_eq_some_iff.mp hit).choose
    have space := data.1
    have stored := data.2 _ _ hit
    let pos := base+208*f.1.1
    have room : pos+208 < 2^64 := by unfold pos; omega
    rw [if_neg (Nat.not_le.mpr inside),Nat.mod_eq_of_lt (by omega : f.1.1*26 < 2^64),
      show 8*(f.1.1*26) = 208*f.1.1 by omega]
    simp only [← show pos = base+208*f.1.1 from rfl,Nat.mod_eq_of_lt (by omega : pos+64 < 2^64),
      Nat.mod_eq_of_lt (by omega : pos+72 < 2^64),Nat.mod_eq_of_lt (by omega : pos+80 < 2^64)]
    have len : b 4 = f.2.1.length := ok.args.1
    have first : ∀ h : 0 < f.2.1.length, m.word (b 2) = f.2.1[0]'h := fun h => ok.args.2.2.2 0 h
    cases t : inst.other.code with
    | Wasm xs =>
      rw [t] at stored
      change codeAt m pos (.Wasm xs) at stored
      rw [if_pos stored.1]
      exact body m b base all f inst xs ok hit room stored
    | Output =>
      rw [t] at stored
      change m.word (pos+64) % 2^32 = 2 at stored
      simp only [stored,if_true,if_false,show (2:Nat) ≠ 0 by decide,ok.functionId,len]
      by_cases good : f.1.2 ≠ 0
      · simp only [if_pos good]; rfl
      simp only [if_neg good]
      by_cases has : 0 < f.2.1.length
      · rw [if_pos has,List.getElem?_eq_getElem has]
        exact ⟨first has,by unfold Invocation.Memory.word; exact Relocate.wordFits _ _⟩
      · rw [if_neg has,List.getElem?_eq_none (Nat.le_of_not_gt has)]; rfl
    | Input xs =>
      rw [t] at stored
      change codeAt m pos (.Input xs) at stored
      obtain ⟨tag,n,bytes⟩ := stored
      simp only [tag,if_false,show (1:Nat) ≠ 0 by decide,show (1:Nat) ≠ 2 by decide,
        ok.functionId,len,n]
      by_cases good : f.1.2 ≠ 0
      · simp only [if_pos good]; rfl
      simp only [if_neg good]
      by_cases has : 0 < f.2.1.length
      · rw [if_pos has,List.getElem?_eq_getElem has,first has]
        exact input _ _ _ _ _ _ _ _ bytes
      · rw [if_neg has,List.getElem?_eq_none (Nat.le_of_not_gt has)]; rfl

end CycleDispatch
