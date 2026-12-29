-- SPDX-License-Identifier: Apache-2.0
import SailX86.Float
set_option maxRecDepth 8192
open Isa Float.Model Float.Model.UnpackedFloat Format SailX86.Fp
attribute [local irreducible] packComponents F64.signed Nat.pow Nat.mul Nat.mod Nat.add

-- The proof may change for independent replay; its statement must not.
example : ∀ (s : Sign) (e m : Nat), e < 2048 →
    packComponents binary64 s (.ofNat _ e) (.ofNat _ m) =
      F64.signed (minus s) (e * 2 ^ 52 + m % 2 ^ 52) :=
  @components
