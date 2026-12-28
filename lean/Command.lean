-- SPDX-License-Identifier: Apache-2.0
namespace Command

inductive Result (α ε : Type) where
  | Ok (value : α)
  | Err (fault : ε)

inductive Fault where
  | Unsupported
  | Trap
  | Exhausted

inductive Response where
  | Numbers (values : List Nat)
  | Written (bytes : List Nat)

open Result Fault Response List
abbrev Report := Result (Response × Nat × Nat) Fault
abbrev Reply := Result (Response × Nat × Nat × Nat) Nat

inductive Provider where
  | WasmModule (xs : List Nat)
  | Bytes (xs : List Nat)
  | Sink (limit : Nat)

open Provider
abbrev Providers := List (List Nat × Provider)
abbrev Request := List Nat × Option (List Nat) × Option (List Nat)
private def get_or (xs : List Nat) (i d : Nat) := xs[i]?.getD d

-- Begin AnTT equations
def Octets : List Nat → Prop
  | xs => ∀ i, get_or xs i 0 < 256

def Supplied : Provider → Prop
  | (WasmModule xs) => Octets xs
  | (Bytes xs) => Octets xs
  | (Sink _) => True

def All : {α : Type} → (α → Prop) → List α → Prop
  | _, _, [] => True
  | _, good, x :: xs => good x ∧ All good xs

def Sources : Providers → Prop
  | sources => All (fun item => Supplied item.2) sources

def Words : List Nat → Prop
  | xs => ∀ i, get_or xs i 0 < 2 ^ 64

def Arguments : Option (List Nat) → Prop
  | none => True
  | (some args) => Words args

def Inputs : List Request → Prop
  | items => All (fun item => Arguments item.2.1) items

def Prepared : Providers → List Nat → List Request → Prop
  | providers, input, items => Sources providers ∧ Octets input ∧ Inputs items

def ReportFits : Report → Prop
  | (Err _) => True
  | (Ok (Numbers values, steps, pages)) =>
    Words values ∧ (length values < 2 ^ 64) ∧ (steps < 2 ^ 64) ∧ (pages < 2 ^ 64)
  | (Ok (Written bytes, steps, pages)) =>
    Octets bytes ∧ (length bytes < 2 ^ 64) ∧ (steps < 2 ^ 64) ∧ (pages < 2 ^ 64)

def command : Report → Reply
  | (Err Unsupported) => Err 1
  | (Err Trap) => Err 3
  | (Err Exhausted) => Err 4
  | (Ok (Numbers values, steps, pages)) => Ok (Numbers values, steps, pages, 0)
  | (Ok (Written bytes, steps, pages)) => Ok (Written bytes, steps, pages, length bytes)
-- End AnTT equations

-- Recover vectors of the actual widths without changing any element.
def Fits (w : Nat) (xs : List Nat) :=
  ∃ vs : List (BitVec w), vs.map BitVec.toNat = xs

theorem bounded (w : Nat) (xs : List Nat) :
    (∀ i, get_or xs i 0 < 2 ^ w) ↔ Fits w xs := by
  induction xs with
  | nil =>
    exact ⟨fun _ => ⟨[], rfl⟩, fun _ _ => Nat.pow_pos (by decide)⟩
  | cons x xs ih =>
    constructor
    · intro bounds
      have small : x < 2 ^ w := by simpa [get_or] using bounds 0
      obtain ⟨vs, eq⟩ := ih.mp (fun i => by simpa [get_or] using bounds (i+1))
      exact ⟨BitVec.ofNat w x :: vs, by simp [Nat.mod_eq_of_lt small, eq]⟩
    · rintro ⟨(_|⟨v, vs⟩), eq⟩
      · contradiction
      simp only [List.map_cons, List.cons.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      rintro (_|i)
      · simpa [get_or] using v.isLt
      · simpa [get_or] using ih.mpr ⟨vs, rfl⟩ i

private theorem all_iff (p : α → Prop) (xs : List α) :
    All p xs ↔ ∀ x ∈ xs, p x := by
  induction xs <;> simp_all [All]

def sourceFits : Provider → Prop
  | WasmModule xs | Bytes xs => Fits 8 xs
  | Sink _ => True

theorem prepared (sources : Providers) (input : List Nat) (items : List Request) :
    Prepared sources input items ↔
      (∀ item ∈ sources, sourceFits item.2) ∧ Fits 8 input ∧
      (∀ item ∈ items, ∀ xs, item.2.1 = some xs → Fits 64 xs) := by
  have source (p : Provider) : Supplied p ↔ sourceFits p := by
    cases p <;> first | exact bounded 8 _ | exact Iff.rfl
  have args (a : Option (List Nat)) : Arguments a ↔ ∀ xs, a = some xs → Fits 64 xs := by
    cases a <;> simp [Arguments]
    exact bounded 64 _
  simp only [Prepared, Sources, Inputs, all_iff, source, args]
  rw [show Octets input ↔ Fits 8 input from bounded 8 input]

def byteCount : Response → Nat
  | Numbers _ => 0
  | Written bytes => bytes.length

def recover : Reply → Option Report
  | Err 1 => some (Err Unsupported)
  | Err 3 => some (Err Trap)
  | Err 4 => some (Err Exhausted)
  | Err _ => none
  | Ok (answer, steps, pages, count) =>
    if count = byteCount answer then some (Ok (answer, steps, pages)) else none

theorem exact_result (r : Report) (v : Reply) : command r = v ↔ recover v = some r := by
  constructor
  · rintro rfl
    rcases r with ⟨⟨(_|_), steps, pages⟩⟩ | ⟨(_|_|_)⟩ <;> simp [command, recover, byteCount]
  · intro h
    unfold recover at h
    split at h
    · cases h; rfl
    · cases h; rfl
    · cases h; rfl
    · cases h
    · split at h
      · cases h
        subst_vars
        rename_i answer _ _
        cases answer <;> rfl
      · cases h

theorem unique (a b : Report) (same : command a = command b) : a = b := by
  have ha := (exact_result _ _).mp same
  have hb := (exact_result b _).mp rfl
  exact Option.some.inj (ha.symm.trans hb)

end Command
