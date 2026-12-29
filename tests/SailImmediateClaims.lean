-- SPDX-License-Identifier: Apache-2.0
import SailImmediate
open Isa Isa.Core ProcessorImmediate ProcessorDecoder SailImmediate
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
example : ∀ (base : W) (s : State) (xs : List Byte) (T : SailX86.Setup) (σ : SailX86.St)
    (_loaded : (ProcessorRun.image bs).In base s.mem)
    (_decoder : (ProcessorRun.image ProcessorLeb128.bs).In (target base) s.mem)
    (_pc : s.rip = base) (_len : (length s).toNat = xs.length) (_room : Room s)
    (_sep : Separate s xs) (_bytes : Bytes s.mem (pointer s) xs)
    (_code : CodeSeparate s base bs) (_callee : CodeSeparate s (target base) ProcessorLeb128.bs)
    (_relation : SailX86.Rel T s σ) (_pages : SailX86.Pages T (img base s) (target base))
    (_features : ∀ a, (a-target base).toNat < 50039 → SailX86.Has σ s.mem a)
    (_access : ∀ e, Allowed s xs e → SailX86.Allowed T e),
    ∃ τ out es, SailX86.Goes T Observer.standard (img base s) (target base) s.mem
        (Allowed s xs) s σ es out τ ∧ Result base s out xs ∧ SailX86.Rel T out τ := @SailImmediate.result
