-- SPDX-License-Identifier: Apache-2.0
import ProcessorRun
open Isa Isa.Core
attribute [local irreducible] runM Mem.write

example : ∀ {fetch : Mem → Env} {o : Observer} {n : Nat} {u : Nat → Loc → W}
    {s out : State} {es : List Event},
    runM fetch o n u s = some (out,es) → ∀ (a : W),
    (∀ e ∈ es, e.isStore = true → e.size ≤ (a-e.addr).toNat) →
    out.mem a = s.mem a := @ProcessorRun.runM_memory
