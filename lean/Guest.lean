-- SPDX-License-Identifier: Apache-2.0
import Cycle
import Leb128

namespace Guest
open Entry (Frame Instance result_type)
open Entry.Transition
open Cycle (Store Item Control Transition get_elem?)
open Batch (Address at_index func_addr)
open Integer (eqb leb ltb)
open Arguments (accepts)
open Leb128 (read_u32)
open Command.Fault
open List (length take drop)

abbrev Segment := Nat × Nat × List Address
abbrev Activation := List Nat × Store × List (Nat × Nat)
abbrev Tick := Batch.Bindings → List Item → Control → Activation → List Nat →
  Item → Bool → Option (Control × Activation)
def list_eq (xs ys : List Nat) := xs == ys

-- Begin AnTT equations
def matches_function (instances : List Instance) (addr : Address) (sig : List Nat × List Nat) : Bool :=
    match (at_index instances addr.1) with
      | none => false
      | some m => match (at_index m.other.funcs addr.2) with
          | none => false
          | some f => list_eq f.2.1 sig.1 && list_eq f.2.2 sig.2

def table_lookup : List Segment → Nat → Nat → Option Address → Option Address
  | [], _, _, found => found
  | part :: rest, table, index, found =>
    let offset := index - part.2.1
    let next := cond (eqb part.1 table && leb part.2.1 index && ltb offset (length part.2.2))
                    (get_elem? part.2.2 offset) found
    table_lookup rest table index next

def failed_step (op : Nat) : Command.Fault :=
    cond (eqb op 0 || (leb 40 op && leb op 62) || (leb 109 op && leb op 112) || (leb 127 op && leb op 130)
          || (leb 168 op && leb op 171) || (leb 174 op && leb op 177)) Trap Unsupported

def call_enter (instances : List Instance) (caller : Frame) (callers : List Frame)
    (store : Store) (index : Address) : Transition :=
    match (at_index instances index.1) with
      | none => Failed Unsupported store
      | some m => match (at_index m.other.funcs index.2) with
          | none => Failed Unsupported store
          | some (_, (params, results)) =>
              let top := length caller.2.2.2.2.1
              let base := top - length params
              let args := drop base caller.2.2.2.2.1
              let tag := result_type results
              let saved : Frame := (caller.1, caller.2.1, caller.2.2.1, caller.2.2.2.1, take base caller.2.2.2.2.1, caller.2.2.2.2.2)
              let dest : Frame := (index, args, cond (eqb tag 64) false true, (0, []), [], [])
              cond (leb (length params) top && accepts params args)
                  (cond (leb 1023 (length callers)) (Failed Exhausted store)
                    (Next (dest, callers ++ [ saved ], store))) (Failed Unsupported store)

def indirect (instances : List Instance) (m : Instance) (entries : List Segment)
    (expected slot : Nat) : Option Address :=
    match m.refs.table with
      | none => none
      | some tab => match (table_lookup entries tab.1 slot none) with
          | none => none
          | some addr => match (get_elem? m.other.types expected) with
              | none => none
              | some sig => cond (matches_function instances addr sig) (some addr) none

def call_instruction (tick : Tick) : Cycle.Instruction
  | instances, m, code, (active, callers, store), item =>
    cond (eqb item.1 16 || eqb item.1 17)
      (match (read_u32 item.2) with
        | none => Failed Unsupported store
        | some (target, _) => cond (eqb item.1 17)
            (let top := length active.2.2.2.2.1 - 1
             match (get_elem? active.2.2.2.2.1 top) with
               | none => Failed Unsupported store
               | some slot => match (indirect instances m store.other.2 target (slot % 2 ^ 32)) with
                   | none => Failed Trap store
                   | some index => call_enter instances
                       (active.1, active.2.1, active.2.2.1, active.2.2.2.1, take top active.2.2.2.2.1, active.2.2.2.2.2) callers store index
             )
            (call_enter instances active callers store (func_addr active.1.1 m.refs.functions target))
      )
      (match (tick m.refs code active.2.2.2.1 (active.2.2.2.2.1, store, active.2.2.2.2.2) active.2.1 item active.2.2.1) with
        | none => Failed (failed_step item.1) store
        | some (dest, state) =>
            Next ((active.1, active.2.1, active.2.2.1, dest, state.1, state.2.2), callers, state.2.1)
      )
-- End AnTT equations

-- Table segments are applied in order. A later hit replaces an
-- earlier hit, even when the new target has the wrong signature.
def choose (part : Segment) (table index : Nat) : Option Address :=
  if part.1 = table ∧ part.2.1 ≤ index then part.2.2[index-part.2.1]? else none

theorem last (parts : List Segment) (p : Segment) (table index : Nat) (prior : Option Address) :
    table_lookup (parts ++ [p]) table index prior =
      (choose p table index).or (table_lookup parts table index prior) := by
  induction parts generalizing prior with
  | cons q qs ih => simp only [List.cons_append,table_lookup]; exact ih _
  | nil =>
    simp only [List.nil_append,table_lookup,choose,eqb,leb,ltb,get_elem?]
    by_cases inside : index-p.2.1 < p.2.2.length
    · by_cases hit : p.1 = table ∧ p.2.1 ≤ index
      · simp [hit.1,hit.2,inside,List.getElem?_eq_getElem inside]
      · simp [hit,inside,cond_eq_if]
    · simp [inside,List.getElem?_eq_none (Nat.le_of_not_gt inside)]

theorem resolved (all : List Instance) (m : Instance) (entries : List Segment)
    (j k : Nat) (addr : Address) :
    indirect all m entries j k = some addr ↔
      ∃ tab owner id sig, m.refs.table = some tab ∧
        table_lookup entries tab.1 k none = some addr ∧ m.other.types[j]? = some sig ∧
        all[addr.1]? = some owner ∧ owner.other.funcs[addr.2]? = some (id,sig) := by
  unfold indirect
  cases h : m.refs.table with
  | none => simp
  | some tab =>
    cases t : table_lookup entries tab.1 k none with
    | none => simp [t]
    | some a =>
      simp only [get_elem?]
      cases y : m.other.types[j]? with
      | none => simp [t]
      | some sig =>
        by_cases hit : a = addr
        · subst a
          simp only [matches_function,Batch.indexed]
          cases z : all[addr.1]? with
          | none => simp [t,z]
          | some owner =>
            cases dcl : owner.other.funcs[addr.2]? with
            | none => simp [t,z,dcl]
            | some d =>
              obtain ⟨id,ps,rs⟩ := d
              obtain ⟨qs,ts⟩ := sig
              simp [t,z,dcl,list_eq,cond_eq_if]
        · simp [hit,t,cond_eq_if]

end Guest
