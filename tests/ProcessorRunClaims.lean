-- SPDX-License-Identifier: Apache-2.0
import ProcessorRun
open Isa Isa.Core
attribute [local irreducible] run ProcessorRun.codeEnv

example : ∀ (bs : List Byte) (base : W) (o : Observer) (n : Nat)
    (u : Nat → Loc → W) (s out : State) (es : List Event)
    (_run : run ((ProcessorRun.codeEnv bs base).seenBy o) n u s = some (out,es)),
    ∀ e ∈ es, (e.rip-base).toNat < bs.length :=
  @ProcessorRun.run_inside
