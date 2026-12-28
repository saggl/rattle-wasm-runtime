-- SPDX-License-Identifier: Apache-2.0
import Transfer

namespace ProviderCall
open Transfer Invoke.Visit Command

-- Use the same word view for lookup, the installer and cleanup.
-- Byte strings are read through the separate byte view of the heap.
def heap (s : State) (mem : Constant.Memory) : Load.Heap := ⟨some ∘ s.memory,mem⟩

def frame (s : State) : Frame :=
  ⟨s.regs 5,s.stack 72,s.stack 80,s.stack 192,s.stack 208⟩

-- The caller may lose volatile registers at lookup. The next block
-- receives RBP, R12 and the incremented index in the live frame.
private def handoff (s : State) (scratch : Nat → Nat) (next r12 : Nat) : State :=
  {s with
    regs := fun r => if r = 5 then s.regs 5 else if r = 12 then r12 else scratch r
    stack := fun d => if d = 80 then next else s.stack d}

inductive Action where
  | cleanup (calls : Released)
  | install (args : Call) (after : Next)

def run (s : State) (mem : Constant.Memory) (again : Bool)
    (scratch : Nat → Nat) (f : Call → Wrapper.Regs) : Option Action := do
  let some (pc,next,some r12) := Invoke.Visit.run (heap s mem) again (frame s) | none
  let t := handoff s scratch next r12
  if pc = cleanupOffset then return .cleanup (← dispose t)
  let (args,after) ← Transfer.run pc t f
  return .install args after

-- Project the fields independently using byte offsets in the original
-- record. Module and byte vectors pass the length, never the capacity.
def arguments (s : State) (p : Provider) :=
  let pos := s.regs 5 + s.stack 80*48
  let (dst, payload) := match p with
    | .WasmModule _ => (instantiateOffset, [s.memory (pos+24),s.memory (pos+40),0])
    | .Bytes _ => (inputOffset, [s.memory (pos+24),s.memory (pos+40)])
    | .Sink _ => (outputOffset, [s.memory (pos+24)])
  Call.mk dst (s.rsp+248) ([192,200,208,216,224,232,240].map s.stack)
    (s.memory pos :: s.memory (pos+8) :: payload)

def resumed (s : State) (r : Wrapper.Regs) :=
  if r.rdi = 2 then Next.failure Invoke.providerOffset r.rdi r.rax
  else Next.more Invoke.backOffset (s.regs 5) (s.stack 72) (s.stack 80+1)
    r (saved s)

private theorem passed (s : State) (scratch : Nat → Nat) (p : Provider)
    (inside : s.regs 5 + (s.stack 80+1)*48 < 2^64) (room : s.rsp+312 < 2^64) :
    expected p (handoff s scratch (s.stack 80+1) (s.stack 80*6)) = arguments s p := by
  let pos := s.regs 5 + s.stack 80*48
  have stride : s.stack 80 * 6 * 8 = s.stack 80*48 := by omega
  have field (n : Nat) (ok : n ≤ 40) : (pos+n) % 2^64 = pos+n :=
    Nat.mod_eq_of_lt (by unfold pos; omega)
  have zero : pos % 2^64 = pos := field 0 (by decide)
  cases p <;> simp [expected, arguments, item, handoff, stride, zero,
    field 8 (by decide), field 24 (by decide), field 40 (by decide),
    Nat.mod_eq_of_lt (show s.rsp+248 < 2^64 by omega)]

theorem result {I S : Type} (c : Invoke.Calls I S) (s : State) (mem : Constant.Memory)
    (again : Bool) (scratch : Nat → Nat) (all : List I) (name : List Nat)
    (p : Provider) (f : Call → Wrapper.Regs) (available : s.stack 80 < s.stack 72)
    (bound : s.regs 5 + s.stack 72*48 < 2^64)
    (room : s.rsp+312 < 2^64) (box : s.stack 216+112 < 2^64)
    (view : ready c (heap s mem) (frame s) all)
    (desc : record (heap s mem) (s.regs 5) (s.stack 80) name p) :
    run s mem again scratch f =
      some (match all.findIdx? (fun m => Lookup.text_eq (c.keyOf m) name) with
        | some _ => Action.cleanup (cleanupCalls s)
        | none => Action.install (arguments s p) (resumed s (f (arguments s p)))) := by
  have branch := dispatch c (heap s mem) again (frame s) all name p available bound view desc
  simp only [run, branch, destination, Option.bind_eq_bind, Option.some_bind]
  simp only [frame]
  cases all.findIdx? (fun m => Lookup.text_eq (c.keyOf m) name) with
  | some _ =>
    have dropped : dispose (handoff s scratch (s.stack 80+1) (s.stack 80*6)) = some (cleanupCalls s) :=
      disposed (handoff s scratch (s.stack 80+1) (s.stack 80*6)) room box
    simp only [cleanupOffset, if_true, dropped, Option.bind_eq_bind, Option.some_bind]
    rfl
  | none =>
    have fresh : entry p ≠ cleanupOffset := by cases p <;> simp [entry, cleanupOffset]
    have args := passed s scratch p (by omega) room
    simp only [if_neg fresh, Transfer.result, args,
      Option.bind_eq_bind, Option.some_bind]
    rfl

end ProviderCall
