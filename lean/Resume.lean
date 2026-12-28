-- SPDX-License-Identifier: Apache-2.0
import ResumeCode
import CycleDispatch

namespace Resume
open Invocation (Memory)
open Entry (Frame)
open Cycle (Resources Store Transition)
open Evaluate (Block)
open Results (Buffer Resize)
open CycleDispatch (operands)

abbrev Exit := Memory × Block
abbrev Layout := Evaluate.Layout Resources

-- The two vector headers at RDI and RSI have been copied to the
-- callee's stack. RDX supplies the store. Only live result fields
-- matter on failure, since evaluate reads their low bytes.
def failed (tag ptr : Nat) : Block :=
  fun i => if i = 0 then tag else if i = 1 then ptr else if i = 5 then 3 else 0

def pop (m : Memory) (v : Buffer) :=
  if v.len = 0 then none else
    some (m.word ((v.ptr+8*((v.len-1) % 2^64)) % 2^64))

def finish (m : Memory) (v : Buffer) (ptr : Nat) : Block :=
  if v.len ≤ 1 then
    let x := pop m v
    fun i => if i = 0 then ptr else if i = 1 then x.isSome.toNat else
      if i = 2 then x.getD 0 else if i = 5 then 2 else 0
  else failed 2 ptr

-- Only indices 0..15 are frame words. The four remaining words
-- of the machine are loaded from RSI and RDX.
def load (m : Memory) (pos : Nat) : Block :=
  fun i => if i.val < 16 then m.word ((pos+8*i.val) % 2^64) else 0

def rebuild (saved : Block) (values prev : Buffer) (ptr : Nat) : Block :=
  fun i => match i.val with
    | 10 => values.ptr | 11 => values.cap | 12 => values.len
    | 16 => prev.ptr | 17 => prev.cap | 18 => prev.len | 19 => ptr
    | _ => saved i

def restore (resize : Resize) (slot : Nat) (m : Memory) (v c : Buffer) (ptr : Nat) : Exit :=
  let n := c.len-1
  let saved := load m (c.ptr + 8*((n*16) % 2^64))
  let (after,r) := match pop m v with
    | none => (m,operands saved)
    | some x => Results.append resize slot m (operands saved) x
  (after,rebuild saved r {c with len := n} ptr)

def run (resize : Resize) (limit sp : Nat) (m : Memory) (v c : Buffer) (ptr : Nat) :
    Option Exit := do
  guard ResumeCode.checked
  guard (limit+560 ≤ sp ∧ sp < 2^63)
  if c.len = 0 then return (m,finish m v ptr)
  else return restore resize (sp-560+176) m v c ptr

def returned (l : Layout) (out : Option Exit) (t : Transition) :=
  ∃ after b, out = some (after,b) ∧ Evaluate.transition l after b t

attribute [local irreducible] Invocation.Memory.word

private theorem popped (m : Memory) (v : Buffer) (xs : List Nat)
    (data : Results.stored m v xs) :
    pop m v = xs[xs.length-1]? ∧ ∀ x, pop m v = some x → x < 2^64 := by
  obtain ⟨len,cap,room,words⟩ := data
  unfold pop
  by_cases empty : v.len = 0
  · have done : xs.length ≤ xs.length-1 := by omega
    simp [empty,List.getElem?_eq_none done]
  · have inside : xs.length-1 < xs.length := by omega
    rw [if_neg empty,len,Nat.mod_eq_of_lt (by omega : xs.length-1 < 2^64),
      Nat.mod_eq_of_lt (by omega : v.ptr+8*(xs.length-1) < 2^64)]
    refine ⟨by rw [words _ inside,List.getElem?_eq_getElem inside],?_⟩
    intro x h
    rw [← Option.some.inj h]
    unfold Invocation.Memory.word
    exact Relocate.wordFits _ _

theorem terminal (l : Layout) (m : Memory) (v : Buffer) (ptr : Nat) (xs : List Nat) (s : Store)
    (data : Results.stored m v xs) (state : l.store m ptr s) :
    Evaluate.transition l m (finish m v ptr) (Cycle.finish_values xs s) := by
  obtain ⟨same,fits⟩ := popped m v xs data
  simp only [Cycle.finish_values,Cycle.get_elem?,← same,finish,data.1,Integer.ltb]
  by_cases ok : xs.length ≤ 1
  · rw [if_pos ok,decide_eq_false (Nat.not_lt.mpr ok),cond_false]
    cases hit : pop m v with
    | none => exact ⟨rfl,state,show (0:Nat) % 2^32 ≠ 1 by decide⟩
    | some x => exact ⟨rfl,state,rfl,rfl,fits x hit⟩
  · rw [if_neg ok,decide_eq_true (Nat.lt_of_not_ge ok),cond_true]
    exact ⟨rfl,rfl,state⟩

def withStack (f : Frame) (xs : List Nat) : Frame :=
  (f.1,f.2.1,f.2.2.1,f.2.2.2.1,xs,f.2.2.2.2.2)

-- When the caller's stack moves, use only the allocation actually
-- returned by resize. The old capacity is preserved without a move.
def allocation (resize : Resize) (slot : Nat) (m : Memory) (b r : Buffer) :=
  (r.ptr = b.ptr ∧ r.cap = b.cap) ∨
    (b.len = b.cap ∧ r.cap = max 4 (2*b.len) ∧
     r.ptr = (Results.allocate resize slot m b r.cap).1)

private theorem pushed (resize : Resize) (slot : Nat) (m : Memory) (b : Buffer) (x : Nat)
    (room : b.ptr + 8*b.cap < 2^64) :
    allocation resize slot m b (Results.append resize slot m b x).2 := by
  unfold Results.append
  split
  · rename_i full
    right
    refine ⟨full,?_,rfl⟩
    change (if (b.len*2)%2^64 ≥ 4 then (b.len*2)%2^64 else 4) = max 4 (2*b.len)
    rw [Nat.mod_eq_of_lt (by omega)]
    split <;> omega
  · exact Or.inl ⟨rfl,rfl⟩

-- The layout must be stable under updates to the saved operand
-- allocation. P describes all remaining live data, including the
-- shortened caller vector, the caller's locals and the current store.
def caller (l : Layout) (resize : Resize) (slot : Nat) (m : Memory) (saved : Block)
    (tail : Buffer) (ptr : Nat) (f : Frame) (prev : List Frame) (s : Store) :=
  let b := operands saved
  ∃ P, Results.valid P m b f.2.2.2.2.1 ∧ Results.growth resize slot P m b f.2.2.2.2.1 ∧
    ∀ after r xs, allocation resize slot m b r → Results.valid P after r xs →
      l.active after (rebuild saved r tail ptr) (withStack f xs,prev,s)

def ready (l : Layout) (resize : Resize) (sp : Nat) (c : Buffer) (ptr : Nat)
    (prev : List Frame) (s : Store) (m : Memory) :=
  l.store m ptr s ∧ c.len = prev.length ∧ c.len ≤ c.cap ∧ c.ptr+128*c.cap < 2^64 ∧
  ∀ i f, i+1 = prev.length → prev[i]? = some f →
    caller l resize (sp-560+176) m (load m (c.ptr+128*i)) {c with len := i}
      ptr f (prev.take i) s

private theorem resumed (l : Layout) (resize : Resize) (sp : Nat) (m : Memory)
    (v c : Buffer) (ptr : Nat) (xs : List Nat) (prev : List Frame) (s : Store)
    (data : Results.stored m v xs) (live : ready l resize sp c ptr prev s m)
    (has : c.len ≠ 0) :
    let out := restore resize (sp-560+176) m v c ptr
    Evaluate.transition l out.1 out.2 (Cycle.resume xs prev s) := by
  obtain ⟨_,len,cap,room,top⟩ := live
  let i := prev.length-1
  have inside : i < prev.length := by unfold i; omega
  have hit := List.getElem?_eq_getElem inside
  obtain ⟨P,valid,growth,represented⟩ := top i _ (by unfold i; omega) hit
  obtain ⟨same,fits⟩ := popped m v xs data
  simp only [restore,len,Cycle.resume,Cycle.get_elem?,← same,hit,
    Nat.mod_eq_of_lt (show (prev.length-1)*16 < 2^64 by omega),
    show 8*((prev.length-1)*16) = 128*(prev.length-1) by omega]
  cases h : pop m v with
  | none => exact represented _ _ _ (Or.inl ⟨rfl,rfl⟩) valid
  | some x =>
    exact represented _ _ _ (pushed _ _ _ _ _ valid.1.2.2.1)
      (Results.appended _ _ _ _ _ _ _ valid growth (fits x h))

theorem result (l : Layout) (resize : Resize) (limit sp : Nat) (m : Memory)
    (v c : Buffer) (ptr : Nat) (xs : List Nat) (prev : List Frame) (s : Store)
    (space : limit+560 ≤ sp) (user : sp < 2^63)
    (data : Results.stored m v xs) (live : ready l resize sp c ptr prev s m) :
    returned l (run resize limit sp m v c ptr) (Cycle.resume xs prev s) := by
  simp only [run,guard,ResumeCode.matched,space,user,and_self,if_true,pure_bind]
  by_cases empty : c.len = 0
  · have done : prev = [] := by simpa using live.2.1.symm.trans empty
    subst prev
    rw [if_pos empty]
    exact ⟨_,_,rfl,terminal _ _ _ _ _ _ data live.1⟩
  · rw [if_neg empty]
    exact ⟨_,_,rfl,resumed _ _ _ _ _ _ _ _ _ _ data live empty⟩

end Resume
