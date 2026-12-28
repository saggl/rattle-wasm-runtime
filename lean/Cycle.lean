-- SPDX-License-Identifier: Apache-2.0
import Entry
import Output

namespace Cycle
open Entry (Frame Instance)
open Entry.Implementation Entry.Transition
open Integer (ltb eqb leb)
open Command.Result Command.Fault
open List (length take)
open Batch (at_index)

abbrev Resources := List (Nat × Nat × List (List Nat)) × List (Nat × Nat × List Batch.Address)
abbrev Store := Batch.Store Resources
abbrev State := Entry.State Resources
abbrev Transition := Entry.Transition Resources
abbrev Item := Nat × List Nat
abbrev Instruction := List Instance → Instance → List Item → State → Item → Transition
abbrev Control := Nat × List (Option Nat × Nat × Bool)

def unpack (s : Store) : Output.Store := ⟨s.other.1,s.pages_left,s.globals,s.other.2,s.output⟩
def pack (s : Output.Store) : Store := ⟨s.globals,s.pages_left,s.output,s.memories,s.entries⟩

def write_byte (s : Store) (x : Nat) : Command.Result Store (Command.Fault × Store) :=
  match Output.write_byte (unpack s) x with
  | Ok t => Ok (pack t)
  | Err (fault,t) => Err (fault,pack t)

private def get_elem? (xs : List α) (i : Nat) := xs[i]?

-- Begin AnTT equations
def finish_values (values : List Nat) (store : Store) : Transition :=
    cond (ltb 1 (length values)) (Failed Unsupported store)
      (Finished store (get_elem? values (length values - 1)))

def resume (values : List Nat) (callers : List Frame) (store : Store) : Transition :=
    let i := length callers - 1
    match (get_elem? callers i) with
      | none => finish_values values store
      | some caller =>
          let stack : List Nat := match (get_elem? values (length values - 1)) with
            | none => caller.2.2.2.2.1
            | some x => caller.2.2.2.2.1 ++ [ x ]
          Next ((caller.1, caller.2.1, caller.2.2.1, caller.2.2.2.1, stack, caller.2.2.2.2.2), take i callers, store)

def cycle (call_instruction : Instruction) (instances : List Instance) : State → Transition
  | (active, callers, store) =>
    let pc := active.2.2.2.1.1
    let next : Control := (pc + 1, active.2.2.2.1.2)
    let pending : Frame := (active.1, active.2.1, active.2.2.1, next, active.2.2.2.2.1, active.2.2.2.2.2)
    match (at_index instances active.1.1) with
      | none => Failed Unsupported store
      | some m => match m.other.code with
          | Output => cond (eqb active.1.2 0)
              (match (at_index active.2.1 0) with
                | none => Failed Unsupported store
                | some value => match (write_byte store value) with
                    | Err (fault, state) => Failed fault state
                    | Ok state => resume [] callers state
              ) (Failed Unsupported store)
          | Input bytes => cond (eqb active.1.2 0)
              (match (at_index active.2.1 0) with
                | none => Failed Unsupported store
                | some offset => match (at_index bytes offset) with
                    | none => Failed Trap store
                    | some byte => resume [ byte ] callers store
              ) (Failed Unsupported store)
          | Wasm bodies => match (at_index bodies active.1.2) with
              | none => Failed Unsupported store
              | some body => cond (leb (length body.2) pc)
                  (resume active.2.2.2.2.1 callers store)
                  (match (get_elem? body.2 pc) with
                    | none => Failed Unsupported store
                    | some item => call_instruction instances m body.2 (pending, callers, store) item
                  )
-- End AnTT equations

inductive Task where
  | fail (fault : Command.Fault)
  | read (byte : Nat)
  | emit (value : Nat)
  | leave
  | execute (inst : Instance) (code : List Item) (item : Item)

def pc (f : Frame) := f.2.2.2.1.1
def pending (f : Frame) : Frame :=
  (f.1,f.2.1,f.2.2.1,(pc f+1,f.2.2.2.1.2),f.2.2.2.2.1,f.2.2.2.2.2)

def select (all : List Instance) (f : Frame) : Task :=
  match all[f.1.1]? with
  | none => .fail Unsupported
  | some m => match m.other.code with
    | Wasm bodies =>
      match bodies[f.1.2]? with
      | none => .fail Unsupported
      | some body =>
        match body.2[pc f]? with
        | none => .leave
        | some item => .execute m body.2 item
    | Input bytes =>
      if f.1.2 ≠ 0 then .fail Unsupported else
      match f.2.1[0]? with
      | none => .fail Unsupported
      | some off => match bytes[off]? with
        | none => .fail Trap
        | some b => .read b
    | Output =>
      if f.1.2 ≠ 0 then .fail Unsupported else
      match f.2.1[0]? with
      | none => .fail Unsupported
      | some x => .emit x

def perform (exec : Instruction) (all : List Instance) (f : Frame) (prev : List Frame) (s : Store) :
    Task → Transition
  | .fail fault => Failed fault s
  | .read x => resume [x] prev s
  | .emit x => match write_byte s x with
    | Err (fault,t) => Failed fault t
    | Ok t => resume [] prev t
  | .leave => resume f.2.2.2.2.1 prev s
  | .execute m code item => exec all m code (pending f,prev,s) item

theorem dispatch (exec : Instruction) (all : List Instance) (f : Frame)
    (prev : List Frame) (s : Store) :
    cycle exec all (f,prev,s) = perform exec all f prev s (select all f) := by
  simp only [cycle,Batch.indexed,select,pc,get_elem?]
  cases all[f.1.1]? with
  | none => rfl
  | some m =>
    simp only
    cases m.other.code with
    | Wasm bodies =>
      simp only
      cases bodies[f.1.2]? with
      | none => rfl
      | some body =>
        simp only
        by_cases done : body.2.length ≤ pc f
        · simp only [pc] at done
          rw [List.getElem?_eq_none done]
          simp [leb,done,perform]
        · simp only [pc] at done
          rw [show leb body.2.length f.2.2.2.1.1 = false from decide_eq_false done]
          cases h : body.2[f.2.2.2.1.1]? with
          | none => exact (done (List.getElem?_eq_none_iff.mp h)).elim
          | some item => rfl
    | Input bytes =>
      by_cases good : f.1.2 = 0
      · simp only [good,eqb,ne_eq,if_neg (show ¬ ((0:Nat) ≠ 0) from fun h => h rfl),beq_self_eq_true,cond_true]
        cases f.2.1[0]? with
        | none => rfl
        | some off => simp only; cases bytes[off]? <;> rfl
      · simp [eqb,good,perform,show (f.1.2 == 0) = false from by simpa using good]
    | Output =>
      by_cases good : f.1.2 = 0
      · simp only [good,eqb,ne_eq,if_neg (show ¬ ((0:Nat) ≠ 0) from fun h => h rfl),beq_self_eq_true,cond_true]
        cases f.2.1[0]? <;> rfl
      · simp [eqb,good,perform,show (f.1.2 == 0) = false from by simpa using good]

end Cycle
