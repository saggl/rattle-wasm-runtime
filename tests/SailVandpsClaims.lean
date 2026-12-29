-- SPDX-License-Identifier: Apache-2.0
import SailX86.All
open Isa Isa.Core Isa.X86 Isa.X86.Dec SailX86

example : (
  { map := 1, pp := 0, op := 0x54,
    ins bs h := vI .vandps [.v (reg4 h.r (regF bs h.k)) h.vl,
      .v h.v h.vl, (h.rm bs).vop h.vl] } : VRow).Sound :=
  @vAndps
