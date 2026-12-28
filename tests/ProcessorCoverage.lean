-- SPDX-License-Identifier: Apache-2.0
-- Audit decoded prefixes; a reported gap is a proved failure, not a skipped success.
import Isa.X86.Decode
import Isa.Run
open Isa Isa.Core Isa.X86
namespace ProcessorCoverage
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
inductive End where
  | complete | decode | semantics | length | fuel
  deriving DecidableEq, Repr
-- Each successful step consumes a positive number of bytes entirely inside the list.
def scan : Nat → List Byte → Nat × Nat × End
  | _, [] => (0, 0, .complete)
  | 0, _ => (0, 0, .fuel)
  | fuel+1, bs =>
    match decode bs with
    | none => (0, 0, .decode)
    | some (i,n) => if n = 0 ∨ bs.length < n then (0,0,.length) else
      if (sem i).isSome then
        let (offset,count,last) := scan fuel (bs.drop n)
        (n+offset,count+1,last)
      else (0,0,.semantics)

-- CASES

end ProcessorCoverage
