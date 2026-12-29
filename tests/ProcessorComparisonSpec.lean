-- SPDX-License-Identifier: Apache-2.0
import Isa.Word

-- INTEGER SPECIFICATION

namespace ProcessorComparison
open Isa
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def same (x y sign : W) : Prop := (x.toNat < sign.toNat ↔ y.toNat < sign.toNat)
instance (x y sign : W) : Decidable (same x y sign) := by unfold same; infer_instance

def signedLess (x y sign : W) : Prop :=
  if same x y sign then x.toNat < y.toNat else sign.toNat ≤ x.toNat
instance (x y sign : W) : Decidable (signedLess x y sign) := by unfold signedLess; infer_instance

def condition (i : Fin 24) (x y sign op : W) : Prop :=
  (if i.val < 12 then ¬same x y sign else same x y sign) ∧
  match i.val % 12 with
  | 0 => op.toNat % 256 ∉ [70,71,72,73,74,75,76,77,78]
  | 1 => op.toNat % 256 = 78
  | 2 => op.toNat % 256 = 77
  | 3 => op.toNat % 256 = 76 ∧ signedLess x y sign
  | 4 => op.toNat % 256 = 76 ∧ ¬signedLess x y sign
  | 5 => op.toNat % 256 = 75
  | 6 => op.toNat % 256 = 74 ∧ signedLess x y sign
  | 7 => op.toNat % 256 = 74 ∧ ¬signedLess x y sign
  | 8 => op.toNat % 256 = 73
  | 9 => op.toNat % 256 = 72
  | 10 => op.toNat % 256 = 71
  | _ => op.toNat % 256 = 70

def arm (x y sign op : W) : Fin 12 :=
  if op.toNat % 256 = 70 then 11 else
  if op.toNat % 256 = 71 then 10 else
  if op.toNat % 256 = 72 then 9 else
  if op.toNat % 256 = 73 then 8 else
  if op.toNat % 256 = 74 then (if signedLess x y sign then 6 else 7) else
  if op.toNat % 256 = 75 then 5 else
  if op.toNat % 256 = 76 then (if signedLess x y sign then 3 else 4) else
  if op.toNat % 256 = 77 then 2 else
  if op.toNat % 256 = 78 then 1 else 0

def choose (x y sign op : W) : Fin 24 :=
  if same x y sign then ⟨(arm x y sign op).val+12, by have := (arm x y sign op).isLt; omega⟩
  else ⟨(arm x y sign op).val, by have := (arm x y sign op).isLt; omega⟩

theorem condition_chosen (x y sign op : W) : condition (choose x y sign op) x y sign op := by
  unfold choose arm
  repeat' split
  all_goals dsimp [condition]
  all_goals simp_all
  all_goals first | exact True.intro | exact ⟨by decide +kernel, True.intro⟩
end ProcessorComparison
