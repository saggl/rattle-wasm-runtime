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

def command : Report → Reply
-- Begin AnTT equations
  | (Err Unsupported) => Err 1
  | (Err Trap) => Err 3
  | (Err Exhausted) => Err 4
  | (Ok (Numbers values, steps, pages)) => Ok (Numbers values, steps, pages, 0)
  | (Ok (Written bytes, steps, pages)) => Ok (Written bytes, steps, pages, length bytes)
-- End AnTT equations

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
