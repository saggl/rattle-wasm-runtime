-- SPDX-License-Identifier: Apache-2.0
-- Expanded result, exact data reads and instruction-image membership.
import ProcessorArguments

open Isa Isa.Core ProcessorArguments

-- Compare these applications without unfolding an entire symbolic machine or
-- expanding little-endian reads while checking a deliberately altered type.
attribute [local irreducible] Mem.word runM RuntimeArguments.accepts

example : ∀ (base : W) (s : State) (ts : List Byte) (xs : List W)
    (_loaded : (ProcessorRun.image (arguments.map (BitVec.ofNat 8))).In base s.mem)
    (_pc : s.rip = base)
    (_params : bytesAt s.mem (s.reg 7) ts) (_args : wordsAt s.mem (s.reg 2) xs)
    (_paramsLen : s.reg 6 = BitVec.ofNat 64 ts.length)
    (_argsLen : s.reg 1 = BitVec.ofNat 64 xs.length)
    (_paramBound : ts.length < 2^64) (_argBound : xs.length < 2^64) (u : Nat → Loc → W),
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out, es) ∧
      (out.reg 0 = BitVec.ofNat 64 (RuntimeArguments.accepts (ts.map BitVec.toNat)
        (xs.map BitVec.toNat)).toNat ∧
       out.mem = s.mem ∧ out.rip = s.mem.word (s.reg 4) 8 0 ∧ out.reg 4 = s.reg 4 + 8 ∧
       ∀ l, l ∈ [3,5,6,7,12,13,14,15] → out.reg l = s.reg l) ∧
      ∀ e ∈ es, (e.isStore = false ∧ (e.size = 0 ∨
        ((e.addr = s.reg 4 ∧ e.size = 8) ∨
          (∃ j < ts.length, e.addr = s.reg 7 + BitVec.ofNat 64 j ∧ e.size = 1) ∨
          (∃ j < xs.length, e.addr = s.reg 2 + BitVec.ofNat 64 (8*j) ∧ e.size = 8)))) ∧ (e.rip-base).toNat < 93 :=
  @ProcessorArguments.traced
