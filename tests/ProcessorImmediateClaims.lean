-- SPDX-License-Identifier: Apache-2.0
import ProcessorImmediate
open Isa Isa.Core ProcessorImmediate ProcessorDecoder
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write BitVec.add BitVec.sub

example : ∀ (base : W) (s : State) (xs : List Byte) (u : Nat → Loc → W),
    (ProcessorRun.image bs).In base s.mem →
    (ProcessorRun.image ProcessorLeb128.bs).In (base-49980) s.mem →
    s.rip = base → (s.mem.word (s.reg 4+80) 8 0).toNat = xs.length →
    ((s.reg 4).toNat < 2^63 ∧ (s.reg 15).toNat+160 ≤ (s.reg 4).toNat) →
    (∀ a ∈ pointers (s.mem.word (s.reg 4+72) 8 0) xs,
      a.toNat < (s.reg 4).toNat-160 ∨ (s.reg 4).toNat ≤ a.toNat) →
    Bytes s.mem (s.mem.word (s.reg 4+72) 8 0) xs →
    (∀ i < 59, (base+BitVec.ofNat 64 i).toNat < (s.reg 4).toNat-160 ∨
      (s.reg 4).toNat ≤ (base+BitVec.ofNat 64 i).toNat) →
    (∀ i < 161, (base-49980+BitVec.ofNat 64 i).toNat < (s.reg 4).toNat-160 ∨
      (s.reg 4).toNat ≤ (base-49980+BitVec.ofNat 64 i).toNat) →
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      ((match RuntimeLeb128.u32_prefix (xs.map BitVec.toNat) with
        | none => out.rip = base+2287 ∧ out.reg 0 = 0 ∧ out.reg 10 = 0
        | some (v,k) => out.rip = (if s.mem (s.reg 4+168) = 17 then base+59 else base+218) ∧
            out.reg 0 = 1 ∧ out.reg 10 = 1 ∧ (out.reg 2).toNat = v ∧ (out.reg 9).toNat = v ∧
            (out.reg 5).toNat = v ∧ (out.reg 1).toNat = k) ∧
       out.reg 3 = s.reg 3 ∧ out.reg 4 = s.reg 4 ∧
       (∀ l, l ∉ [0,1,2,4,5,6,7,9,10,16,17,18,19] → out.reg l = s.reg l) ∧
       (∀ a : W, a.toNat < (s.reg 4).toNat-160 ∨ (s.reg 4).toNat ≤ a.toNat → out.mem a = s.mem a)) ∧
      ∀ e ∈ es,
        ((e.isStore = false ∧ e.size = 0) ∨
         (e.isStore = false ∧ e.size = 1 ∧ e.addr ∈ pointers (s.mem.word (s.reg 4+72) 8 0) xs) ∨
         (e.size = 8 ∧ (s.reg 4).toNat-160 ≤ e.addr.toNat ∧ e.addr.toNat+8 ≤ (s.reg 4).toNat) ∨
         (e.isStore = false ∧ e.size = 8 ∧ e.addr ∈ [s.reg 4+72,s.reg 4+80]) ∨
         (e.isStore = false ∧ e.size = 1 ∧ e.addr = s.reg 4+168)) ∧
        ((ProcessorRun.image bs).Runs base e ∨ (ProcessorRun.image ProcessorLeb128.bs).Runs (base-49980) e) :=
  @ProcessorImmediate.result

example : ∀ (base : W) (s out : State) (xs : List Byte),
    Separate s xs → Bytes s.mem (pointer s) xs → Result base s out xs → Bytes out.mem (pointer s) xs :=
  @ProcessorImmediate.input_preserved
