-- SPDX-License-Identifier: Apache-2.0
namespace Machine

inductive Outcome (Store Fault : Type) where
  | Ok (result : Store × Option Nat)
  | Err (error : Fault × Store)

inductive Step (Frame Store Fault : Type) where
  | More (next : Frame) (prev : List Frame) (state : Store)
  | Done (out : Outcome Store Fault)

open Outcome Step List

-- The accounting argument applies to any deterministic instruction semantics.
variable {Frame Store Instance Fault : Type} (Exhausted : Fault)
variable (step_once : List Instance → Frame → List Frame → Store → Step Frame Store Fault)

-- Begin AnTT equations
def evaluate : Nat → List Instance → Frame → List Frame → Store → Outcome Store Fault × Nat
  | 0, _, _, _, s => (Err (Exhausted, s), 0)
  | (Nat.succ fuel), all, f, callers, s =>
    match (step_once all f callers s) with
      | Done result => (result, fuel)
      | More next prev state => evaluate fuel all next prev state

def final_store : Outcome Store Fault → Store
  | (Ok (state, _)) => state
  | (Err (_, state)) => state

def Derives : List Instance → Frame → List Frame → Store → Outcome Store Fault → List Store → Prop
  | _, _, _, _, _, [] => False
  | all, f, prev, s, result, (state :: xs) =>
    match (step_once all f prev s) with
      | Done out => (result = out) ∧ (state = final_store out) ∧ (xs = [])
      | More next callers after => (state = after) ∧ Derives all next callers after result xs

def Prefix : List Instance → Frame → List Frame → Store → Nat → Store → Prop
  | _, _, _, s, 0, stop => s = stop
  | all, f, prev, s, (Nat.succ n), stop =>
    match (step_once all f prev s) with
      | Done _ => False
      | More next callers after => Prefix all next callers after n stop

def Witness : List Instance → Frame → List Frame → Store → Nat → Outcome Store Fault × Nat → Prop
  | all, f, prev, s, fuel, out =>
    (∃ states : List Store, Derives step_once all f prev s out.1 states ∧ (length states + out.2 = fuel)) ∨
    (∃ stop : Store, (out = (Err (Exhausted, stop), 0)) ∧ Prefix step_once all f prev s fuel stop)
-- End AnTT equations

theorem exact_result (all : List Instance) (n : Nat) (f : Frame) (prev : List Frame)
    (s : Store) (out : Outcome Store Fault) (left : Nat) :
    Witness Exhausted step_once all f prev s n (out, left) ↔
      evaluate Exhausted step_once n all f prev s = (out, left) := by
  induction n generalizing f prev s with
  | zero =>
    simp only [Witness, evaluate, Prefix]
    constructor
    · rintro (⟨(_|⟨u, xs⟩), run, count⟩ | ⟨stop, cut, rfl⟩)
      · exact False.elim run
      · simp at count
      · exact cut.symm
    · intro h
      exact Or.inr ⟨s, h.symm, rfl⟩
  | succ n ih =>
    cases move : step_once all f prev s with
    | More g saved t =>
      simp only [evaluate, move, ← ih, Witness, Prefix]
      constructor
      · rintro (⟨(_|⟨u, xs⟩), run, count⟩ | cut)
        · exact False.elim run
        · simp [Derives, move] at run
          exact Or.inl ⟨xs, run.2, by simp [Nat.succ_add] at count; exact count⟩
        · exact Or.inr cut
      · rintro (⟨xs, run, count⟩ | cut)
        · exact Or.inl ⟨t :: xs, by simp [Derives, move, run], by simp [Nat.succ_add, count]⟩
        · exact Or.inr cut
    | Done done =>
      simp only [evaluate, move, Witness, Prefix]
      constructor
      · rintro (⟨(_|⟨u, xs⟩), run, count⟩ | ⟨_, _, h⟩)
        · exact False.elim run
        · simp [Derives, move] at run
          rcases run with ⟨rfl, _, rfl⟩
          simp [Nat.succ_add] at count
          rw [count]
        · exact False.elim h
      · intro h
        cases h
        exact Or.inl ⟨[final_store out], by simp [Derives, move], by simp [Nat.succ_add]⟩

end Machine
