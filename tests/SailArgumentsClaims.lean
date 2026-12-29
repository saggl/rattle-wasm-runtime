-- SPDX-License-Identifier: Apache-2.0
-- Expanded argument semantics, read footprint and Sail setup boundary.
import SailArguments
open Isa Isa.Core ProcessorArguments
attribute [local irreducible] Mem.word RuntimeArguments.accepts SailX86.Has SailX86.Setup.can

example : ∀ (base : W) (s : State) (ts : List Byte) (xs : List W) (T : SailX86.Setup) (σ : SailX86.St)
    (_loaded : (ProcessorRun.image (arguments.map (BitVec.ofNat 8))).In base s.mem)
    (_pc : s.rip = base)
    (_params : bytesAt s.mem (s.reg 7) ts) (_args : wordsAt s.mem (s.reg 2) xs)
    (_paramsLen : s.reg 6 = BitVec.ofNat 64 ts.length)
    (_argsLen : s.reg 1 = BitVec.ofNat 64 xs.length)
    (_paramBound : ts.length < 2^64) (_argBound : xs.length < 2^64)
    (_relation : SailX86.Rel T s σ)
    (_pages : ∀ k < 93+14, T.can (·.r) (base + BitVec.ofNat 64 k) ∧ T.can (·.x) (base + BitVec.ofNat 64 k))
    (_features : ∀ a, (a-base).toNat < 93 → SailX86.Has σ s.mem a)
    (_stack : ∀ j < 8, T.can (·.r) (s.reg 4 + BitVec.ofNat 64 j))
    (_parameterPages : ∀ j < ts.length, T.can (·.r) (s.reg 7 + BitVec.ofNat 64 j))
    (_argumentPages : ∀ j < 8*xs.length, T.can (·.r) (s.reg 2 + BitVec.ofNat 64 j)),
    ∃ τ out es, SailX86.Goes T Observer.standard (ProcessorRun.image (arguments.map (BitVec.ofNat 8))) base s.mem
      (fun e => e.isStore = false ∧ (e.size = 0 ∨
        ((e.addr = s.reg 4 ∧ e.size = 8) ∨
          (∃ j < ts.length, e.addr = s.reg 7 + BitVec.ofNat 64 j ∧ e.size = 1) ∨
          (∃ j < xs.length, e.addr = s.reg 2 + BitVec.ofNat 64 (8*j) ∧ e.size = 8)))) s σ es out τ ∧
      SailX86.Rel T out τ ∧
      (out.reg 0 = BitVec.ofNat 64 (RuntimeArguments.accepts (ts.map BitVec.toNat)
        (xs.map BitVec.toNat)).toNat ∧
       out.mem = s.mem ∧ out.rip = s.mem.word (s.reg 4) 8 0 ∧ out.reg 4 = s.reg 4 + 8 ∧
       ∀ l, l ∈ [3,5,6,7,12,13,14,15] → out.reg l = s.reg l) :=
  @SailArguments.result
