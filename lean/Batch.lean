-- SPDX-License-Identifier: Apache-2.0
import Export

namespace Batch
open Invocation
open Command (Fault Report Response)
open Command.Result Command.Response Command.Fault
open Integer (ltb)
open List (length)

abbrev Address := Nat × Nat
abbrev GlobalRef := Nat × Nat × Bool

structure Bindings where
  functions : List Address
  globals : List GlobalRef
  table : Option (Nat × Nat × Option Nat)
  memory : Option (Nat × Option Nat)

-- Keep all other instance and store data available to run.
structure Instance (I : Type) where
  name : List Nat
  exports : List Export.Item
  refs : Bindings
  other : I

structure Store (S : Type) where
  globals : List Nat
  pages_left : Nat
  output : Option (Nat × List Nat)
  other : S

abbrev Run (I S : Type) := List (Instance I) → Address → List Nat → Store S → Invoke.Fuel →
  Command.Result (Store S × Option Nat) (Fault × Store S) × Invoke.Fuel

variable {I S : Type}

-- Begin AnTT equations
def at_index (xs : List α) (i : Nat) : Option α := cond (ltb i (length xs)) (xs[i]?) none

def func_addr (id : Nat) (funcs : List Address) (i : Nat) : Address :=
    match (at_index funcs i) with | some addr => addr | none => (id, i - length funcs)

def read_global (refs : List GlobalRef) (values : List Nat) (index : Nat) : Option Nat :=
    match (at_index refs index) with | none => none | some g => at_index values g.1

def requests (run : Run I S) : List (Instance I) → Nat → Bool → Store S →
    Invoke.Fuel → Nat → List Nat → List Command.Request → Report
  | _, _, _, store, budget, pages, results, [] =>
    let response : Response := match store.output with
      | none => Numbers results
      | some (_, bytes) => Written bytes
    Ok (response, budget.2, pages - store.pages_left)
  | instances, main, trapped, store, budget, pages, results, (item :: rest) =>
    match (Request.request_id Instance.name instances main trapped item.2.2) with
      | none => Err Unsupported
      | some id => match (at_index instances id) with
        | none => Err Unsupported
        | some m =>
          match item.2.1 with
            | some args => match (Export.exported m.exports item.1 0) with
                | none => Err Unsupported
                | some index =>
                    let (outcome, left) := run instances (func_addr id m.refs.functions index) args store budget
                    match outcome with
                      | Err (fault, _) => Err fault
                      | Ok (next, value) => requests run instances main trapped next left pages
                          (match value with | none => results | some x => results ++ [ x ]) rest
            | none => match (Export.exported m.exports item.1 3) with
                | none => Err Unsupported
                | some index => match (read_global m.refs.globals store.globals index) with
                    | none => Err Unsupported
                    | some x => requests run instances main trapped store budget pages (results ++ [ x ]) rest
-- End AnTT equations

theorem indexed (xs : List α) (i : Nat) : at_index xs i = xs[i]? := by
  by_cases h : i < xs.length
  · simp [at_index, ltb, h]
  · simp [at_index, ltb, h, List.getElem?_eq_none (Nat.le_of_not_lt h)]

inductive Task where
  | call (addr : Address) (args : List Nat)
  | value (x : Nat)

def labels (all : List (Instance I)) (i : Nat) :=
  (all[i]?.map Instance.exports).getD []

def target (all : List (Instance I)) (main : Nat) (failed : Bool) (item : Command.Request) :=
  Export.found all.length (if item.2.1.isSome then 0 else 3) (labels all) item.1
    (Request.request_id Instance.name all main failed item.2.2)

def operation (all : List (Instance I)) (store : Store S) (args : Option (List Nat))
    (hit : Option (Nat × Nat × Nat)) : Option Task := do
  let (i,_,index) ← hit
  let m ← all[i]?
  match args with
  | some xs => return .call (func_addr i m.refs.functions index) xs
  | none => return .value (← read_global m.refs.globals store.globals index)

def perform (run : Run I S) (all : List (Instance I)) (store : Store S) (budget : Invoke.Fuel)
    (results : List Nat) (next : Store S → Invoke.Fuel → List Nat → Report) : Option Task → Report
  | none => Err Unsupported
  | some (.value x) => next store budget (results ++ [x])
  | some (.call addr args) =>
    match run all addr args store budget with
    | (Err (fault,_),_) => Err fault
    | (Ok (state,value),left) => next state left (match value with
        | none => results
        | some x => results ++ [x])

-- Separate export and address resolution from its effect on the
-- remaining batch, preserving the first error and the shared budget.
theorem step (run : Run I S) (all : List (Instance I)) (main : Nat) (failed : Bool)
    (s : Store S) (b : Invoke.Fuel) (pages : Nat) (results : List Nat)
    (item : Command.Request) (rest : List Command.Request) :
    requests run all main failed s b pages results (item :: rest) =
    perform run all s b results (fun state left acc =>
      requests run all main failed state left pages acc rest)
      (operation all s item.2.1 (target all main failed item)) := by
  rw [requests]
  unfold target Export.found
  cases Request.request_id Instance.name all main failed item.2.2 with
  | none => rfl
  | some i =>
    simp only [indexed]
    cases hit : all[i]? with
    | none =>
      have bad := List.getElem?_eq_none_iff.mp hit
      simp [guard, Nat.not_lt_of_ge bad]
      rfl
    | some m =>
      have ok := (List.getElem?_eq_some_iff.mp hit).choose
      cases item.2.1 with
      | none =>
        cases h : Export.exported m.exports item.1 3 with
        | none => simp [guard, ok, labels, hit, h, operation, perform]
        | some j =>
          cases g : read_global m.refs.globals s.globals j <;>
            simp [guard, ok, labels, hit, h, g, operation, perform]
      | some args =>
        cases h : Export.exported m.exports item.1 0 with
        | none => simp [guard, ok, labels, hit, h, operation, perform]
        | some j =>
          rcases r : run all (func_addr i m.refs.functions j) args s b with ⟨(⟨_,_⟩|⟨_,_⟩),_⟩ <;>
            simp [guard, ok, labels, hit, h, r, operation, perform]

end Batch
