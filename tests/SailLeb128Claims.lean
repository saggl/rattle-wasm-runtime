-- SPDX-License-Identifier: Apache-2.0
import SailLeb128
open Isa Isa.Core ProcessorLeb128 ProcessorDecoder
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

example : ∀ (base : W) (s : State) (xs : List Byte) (depth : Nat) (T : SailX86.Setup) (σ : SailX86.St)
    (_loaded : (ProcessorRun.image bs).In base s.mem) (_pc : s.rip = base)
    (_length : (s.reg 6).toNat = xs.length)
    (_bound : (s.reg 2).toNat ≤ 2^32) (_bits : (s.reg 2).toNat ≤ 128^(depth+1)) (_room : Room s depth) (_sep : Separate s xs depth)
    (_bytes : Bytes s.mem (s.reg 7) xs) (_code : CodeSeparate base s depth)
    (_relation : SailX86.Rel T s σ) (_pages : SailX86.Pages T (ProcessorRun.image bs) base)
    (_features : ∀ a, (a-base).toNat < bs.length → SailX86.Has σ s.mem a)
    (_access : ∀ e, Allowed s xs depth e → SailX86.Allowed T e),
    ∃ τ out es, SailX86.Goes T Observer.standard (ProcessorRun.image bs) base s.mem
        (Allowed s xs depth) s σ es out τ ∧ Result s out xs depth ∧ SailX86.Rel T out τ := @SailLeb128.result
