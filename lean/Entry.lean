-- SPDX-License-Identifier: Apache-2.0
import Batch
import Machine

namespace Entry
open Batch (at_index Address)
open Command (Fault)
open Command.Fault Command.Result
open Integer (ltb eqb)
open Arguments (accepts)
open List (length)

abbrev Declaration := Nat × List Nat × List Nat
abbrev Body := List (Nat × Nat) × List (Nat × List Nat)

inductive Implementation where
  | Wasm (bodies : List Body)
  | Input (bytes : List Nat)
  | Output

open Implementation

structure Program where
  types : List (List Nat × List Nat)
  funcs : List Declaration
  code : Implementation

abbrev Instance := Batch.Instance Program
abbrev Frame := Address × List Nat × Bool × (Nat × List (Option Nat × Nat × Bool)) ×
  List Nat × List (Nat × Nat)
abbrev State (S : Type) := Frame × List Frame × Batch.Store S
abbrev Outcome (S : Type) :=
  Command.Result (Batch.Store S × Option Nat) (Fault × Batch.Store S)
inductive Transition (S : Type) where
  | Next (next : State S)
  | Finished (store : Batch.Store S) (value : Option Nat)
  | Failed (fault : Fault) (store : Batch.Store S)

open Transition
abbrev Cycle (S : Type) := List Instance → State S → Transition S

variable {S : Type} (cycle : Cycle S)

-- Begin AnTT equations
def result_type : List Nat → Nat
  | [] => 64
  | (t :: _) => t

def execution : Nat → List Instance → State S → Outcome S × Nat
  | 0, _, machine => (Err (Exhausted, machine.2.2), 0)
  | fuel+1, instances, machine =>
    match (cycle instances machine) with
      | Finished store value => (Ok (store, value), fuel)
      | Failed fault state => (Err (fault, state), fuel)
      | Next next => execution fuel instances next

def code_size : Implementation → Nat → Option Nat
  | (Input _), _ => some 0
  | Output, _ => some 0
  | (Wasm bodies), index => match (at_index bodies index) with
    | none => none
    | some body => some (length body.2)

def run (instances : List Instance) (index : Address) (args : List Nat)
    (store : Batch.Store S) (budget : Invoke.Fuel) : Outcome S × Invoke.Fuel :=
    let invalid : Outcome S × Invoke.Fuel := (Err (Unsupported, store), budget)
    match (at_index instances index.1) with
      | none => invalid
      | some m => match (at_index m.other.funcs index.2) with
          | none => invalid
          | some (_, (params, results)) => match (code_size m.other.code index.2) with
              | none => invalid
              | some size =>
                  let t := result_type results
                  let entry : Frame := (index, args, cond (eqb t 64) false true, (0, []), [], [])
                  let initial : State S := (entry, [], store)
                  let limit : Nat := match budget.1 with
                    | some total => total - budget.2
                    | none => cond (ltb size 1500000) 1500001 (size + 1)
                  let step := execution cycle limit instances initial
                  let used := budget.2 + (limit - step.2)
                  cond (accepts params args)
                      (step.1, (budget.1, cond (ltb used (2 ^ 64)) used (2 ^ 64 - 1))) invalid
-- End AnTT equations

-- Regard one cycle as one metered transition. A terminal step is
-- charged, while a live cut leaves its current store untouched.
def step (instances : List Instance) (f : Frame) (prev : List Frame) (s : Batch.Store S) :
    Machine.Step Frame (Batch.Store S) Fault :=
  match cycle instances (f,prev,s) with
  | Next (g,callers,t) => .More g callers t
  | Finished t value => .Done (.Ok (t,value))
  | Failed fault t => .Done (.Err (fault,t))

def project : Outcome S → Machine.Outcome (Batch.Store S) Fault
  | Ok pair => .Ok pair
  | Err pair => .Err pair

private theorem agrees (all : List Instance) (n : Nat) (f : Frame) (prev : List Frame) (s : Batch.Store S) :
    Machine.evaluate Exhausted (step cycle) n all f prev s =
      Prod.map project id (execution cycle n all (f,prev,s)) := by
  induction n generalizing f prev s with
  | zero => rfl
  | succ n ih =>
    rw [Machine.evaluate,execution,step]
    rcases cycle all (f,prev,s) with ⟨⟨g,callers,t⟩⟩|⟨_,_⟩|⟨_,_⟩
    · exact ih g callers t
    · rfl
    · rfl

theorem trace (all : List Instance) (n : Nat) (f : Frame) (prev : List Frame) (s : Batch.Store S)
    (out : Outcome S) (left : Nat) :
    Machine.Witness Exhausted (step cycle) all f prev s n (project out,left) ↔
      execution cycle n all (f,prev,s) = (out,left) := by
  rw [Machine.exact_result,agrees]
  rcases execution cycle n all (f,prev,s) with ⟨(_|_),_⟩ <;> cases out <;> simp [Prod.map,project]

theorem remaining (all : List Instance) (n : Nat) (s : State S) :
    (execution cycle n all s).2 ≤ n := by
  induction n generalizing s with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [execution]
    cases cycle all s with
    | Next next => exact Nat.le.step (ih next)
    | Finished | Failed => exact Nat.le_succ _

end Entry
