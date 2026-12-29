-- SPDX-License-Identifier: Apache-2.0
import SailImmediate
open Isa Isa.Core ProcessorImmediate ProcessorDecoder SailImmediate
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
example : ∀ (base : W) (s : State) (xs : List Byte)
    (_loaded : (ProcessorRun.image bs).In base s.mem)
    (_decoder : (ProcessorRun.image ProcessorLeb128.bs).In (target base) s.mem)
    (_pc : s.rip = base) (_len : (length s).toNat = xs.length)
    (_sep : Separate s xs) (_bytes : Bytes s.mem (pointer s) xs)
    (_codeRoom : (target base).toNat+50039+14 ≤ 2^21)
    (_stackRoom : 2^21 ≤ (s.reg 4).toNat-160 ∧ (s.reg 4).toNat+169 ≤ 2^22)
    (_limit : (s.reg 15).toNat+160 ≤ (s.reg 4).toNat)
    (_inputs : ∀ a ∈ pointers (pointer s) xs, a.toNat < 2^22)
    (_flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (_mxcsr : (s.reg Loc.mxcsr).toNat < 2^16),
    ∃ T σ τ out es, SailX86.Rel T s σ ∧ SailX86.Pages T (img base s) (target base) ∧
      SailX86.Goes T Observer.standard (img base s) (target base) s.mem
        (Allowed s xs) s σ es out τ ∧ Result base s out xs ∧ SailX86.Rel T out τ := @SailImmediate.hosted
