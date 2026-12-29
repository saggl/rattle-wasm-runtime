-- SPDX-License-Identifier: Apache-2.0
import ProcessorLeb128
open Isa Isa.Core ProcessorLeb128 ProcessorDecoder
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
attribute [local irreducible] Mem.word Mem.write BitVec.add BitVec.sub BitVec.mul

example : ∀ (base : W) (s : State) (xs : List Byte) (depth : Nat) (u : Nat → Loc → W),
    (ProcessorRun.image bs).In base s.mem → s.rip = base →
    (s.reg 6).toNat = xs.length →
    (s.reg 2).toNat ≤ 2^32 → (s.reg 2).toNat ≤ 128^(depth+1) →
    ((s.reg 4).toNat < 2^63 ∧ (s.reg 15).toNat+32*(depth+1) ≤ (s.reg 4).toNat+8) →
    (∀ a ∈ pointers (s.reg 7) xs,
      a.toNat < (s.reg 4).toNat+8-32*(depth+1) ∨ (s.reg 4).toNat ≤ a.toNat) →
    Bytes s.mem (s.reg 7) xs →
    (∀ i < 161, (base+BitVec.ofNat 64 i).toNat < (s.reg 4).toNat+8-32*(depth+1) ∨
      (s.reg 4).toNat ≤ (base+BitVec.ofNat 64 i).toNat) →
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      ((match RuntimeLeb128.unsigned (s.reg 2).toNat (xs.map BitVec.toNat) with
        | none => out.reg 0 = 0
        | some (v,k) => out.reg 0 = 1 ∧ (out.reg 2).toNat = v ∧ (out.reg 1).toNat = k) ∧
       out.reg 3 = s.reg 3 ∧ out.reg 4 = s.reg 4+8 ∧ out.rip = s.mem.word (s.reg 4) 8 0 ∧
       (∀ l, l ∉ [0,1,2,4,6,7,16,17,18,19] → out.reg l = s.reg l) ∧
       (∀ a : W, a.toNat < (s.reg 4).toNat+8-32*(depth+1) ∨ (s.reg 4).toNat ≤ a.toNat →
         out.mem a = s.mem a)) ∧
      ∀ e ∈ es,
        ((e.isStore = false ∧ e.size = 0) ∨
         (e.isStore = false ∧ e.size = 1 ∧ e.addr ∈ pointers (s.reg 7) xs) ∨
         (e.size = 8 ∧ (s.reg 4).toNat+8-32*(depth+1) ≤ e.addr.toNat ∧
           e.addr.toNat+8 ≤ (s.reg 4).toNat+(if e.isStore then 0 else 8))) ∧
        (ProcessorRun.image bs).Runs base e := @ProcessorLeb128.result

example : ∀ (s out : State) (xs : List Byte) (depth : Nat),
    Separate s xs depth → Bytes s.mem (s.reg 7) xs → Result s out xs depth →
    Bytes out.mem (s.reg 7) xs := @ProcessorLeb128.input_preserved
