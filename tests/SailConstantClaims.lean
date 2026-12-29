-- SPDX-License-Identifier: Apache-2.0
import SailConstant
open Isa Isa.Core ProcessorConstant ProcessorDecoder
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
attribute [local irreducible] Mem.word Mem.write BitVec.add BitVec.sub BitVec.mul

example : ∀ (base : W) (s : State) (xs : List Byte) (T : SailX86.Setup) (σ : SailX86.St)
    (_loaded : (ProcessorRun.image bs).In base s.mem) (_pc : s.rip = base)
    (_length : (s.reg 6).toNat = xs.length) (_room : Room s xs) (_sep : Separate s xs)
    (_bytes : Bytes s.mem (s.reg 7) xs) (_code : CodeSeparate base s xs)
    (_relation : SailX86.Rel T s σ) (_pages : SailX86.Pages T (ProcessorRun.image bs) base)
    (_features : ∀ a, (a-base).toNat < bs.length → SailX86.Has σ s.mem a)
    (_access : ∀ e, Allowed s xs e → SailX86.Allowed T e),
    ∃ τ out es, SailX86.Goes T Observer.standard (ProcessorRun.image bs) base s.mem
        (Allowed s xs) s σ es out τ ∧ Result s out xs ∧ SailX86.Rel T out τ := @SailConstant.result

example : ∀ (base : W) (s : State) (xs : List Byte)
    (_loaded : (ProcessorRun.image bs).In base s.mem) (_pc : s.rip = base)
    (_length : (s.reg 6).toNat = xs.length) (_sep : Separate s xs)
    (_bytes : Bytes s.mem (s.reg 7) xs)
    (_codeRoom : base.toNat+bs.length+14 ≤ 2^21)
    (_stackRoom : 2^21 ≤ low s xs ∧ (s.reg 4).toNat+8 ≤ 2^22)
    (_limit : (s.reg 15).toNat+32*frames xs ≤ (s.reg 4).toNat+8)
    (_inputs : ∀ a ∈ pointers (s.reg 7) xs, a.toNat < 2^22)
    (_flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (_mxcsr : (s.reg Loc.mxcsr).toNat < 2^16),
    ∃ T σ τ out es, SailX86.Rel T s σ ∧ SailX86.Pages T (ProcessorRun.image bs) base ∧
      SailX86.Goes T Observer.standard (ProcessorRun.image bs) base s.mem
        (Allowed s xs) s σ es out τ ∧ Result s out xs ∧ SailX86.Rel T out τ := @SailConstant.hosted
