-- SPDX-License-Identifier: Apache-2.0
import SailLeb128
open Isa Isa.Core ProcessorLeb128 ProcessorDecoder
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

example : ∀ (base : W) (s : State) (xs : List Byte) (depth : Nat)
    (_loaded : (ProcessorRun.image bs).In base s.mem) (_pc : s.rip = base)
    (_length : (s.reg 6).toNat = xs.length)
    (_bound : (s.reg 2).toNat ≤ 2^32) (_bits : (s.reg 2).toNat ≤ 128^(depth+1)) (_sep : Separate s xs depth)
    (_bytes : Bytes s.mem (s.reg 7) xs)
    (_codeRoom : base.toNat+bs.length+14 ≤ 2^21)
    (_stackRoom : 2^21 ≤ low s depth ∧ (s.reg 4).toNat+8 ≤ 2^22)
    (_limit : (s.reg 15).toNat+32*(depth+1) ≤ (s.reg 4).toNat+8)
    (_inputs : ∀ a ∈ pointers (s.reg 7) xs, a.toNat < 2^22)
    (_flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (_mxcsr : (s.reg Loc.mxcsr).toNat < 2^16),
    ∃ T σ τ out es, SailX86.Rel T s σ ∧ SailX86.Pages T (ProcessorRun.image bs) base ∧
      SailX86.Goes T Observer.standard (ProcessorRun.image bs) base s.mem
        (Allowed s xs depth) s σ es out τ ∧ Result s out xs depth ∧ SailX86.Rel T out τ := @SailLeb128.hosted
