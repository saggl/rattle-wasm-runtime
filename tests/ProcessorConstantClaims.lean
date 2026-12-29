-- SPDX-License-Identifier: Apache-2.0
import ProcessorConstant
open Isa Isa.Core ProcessorConstant ProcessorDecoder
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
attribute [local irreducible] Mem.word Mem.write BitVec.add BitVec.sub BitVec.mul

example : ∀ (base : W) (s : State) (xs : List Byte) (u : Nat → Loc → W),
    (ProcessorRun.image bs).In base s.mem → s.rip = base →
    (s.reg 6).toNat = xs.length →
    ((s.reg 4).toNat < 2^63 ∧ (s.reg 15).toNat+32*frames xs ≤ (s.reg 4).toNat+8) →
    (∀ a ∈ pointers (s.reg 7) xs,
      a.toNat < (s.reg 4).toNat+8-32*frames xs ∨ (s.reg 4).toNat ≤ a.toNat) →
    Bytes s.mem (s.reg 7) xs →
    (∀ i < 108, (base+BitVec.ofNat 64 i).toNat < (s.reg 4).toNat+8-32*frames xs ∨
      (s.reg 4).toNat ≤ (base+BitVec.ofNat 64 i).toNat) →
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      ((out.reg 0).toNat = RuntimeConstant.constant_bits (xs.map BitVec.toNat) ∧
       out.reg 3 = s.reg 3 ∧ out.reg 4 = s.reg 4+8 ∧ out.rip = s.mem.word (s.reg 4) 8 0 ∧
       (∀ l, l ∉ [0,1,2,4,6,7,10,16,17,18,19] → out.reg l = s.reg l) ∧
       (∀ a : W, a.toNat < (s.reg 4).toNat+8-32*frames xs ∨ (s.reg 4).toNat ≤ a.toNat →
         out.mem a = s.mem a)) ∧
      ∀ e ∈ es,
        ((e.isStore = false ∧ e.size = 0) ∨
         (e.isStore = false ∧ e.size = 1 ∧ e.addr ∈ pointers (s.reg 7) xs) ∨
         (e.size = 8 ∧ (s.reg 4).toNat+8-32*frames xs ≤ e.addr.toNat ∧
           e.addr.toNat+8 ≤ (s.reg 4).toNat+(if e.isStore then 0 else 8))) ∧
        (ProcessorRun.image bs).Runs base e := @ProcessorConstant.result

example : ∀ (s out : State) (xs : List Byte),
    Separate s xs → Bytes s.mem (s.reg 7) xs → Result s out xs →
    Bytes out.mem (s.reg 7) xs := @ProcessorConstant.input_preserved

example : frames [] = 1 := Eq.refl (frames [])
example : ∀ (b : Byte) (xs : List Byte),
    frames (b::xs) = (if b.toNat < 128 then 1 else frames xs+1) :=
  fun b xs => Eq.refl (frames (b::xs))
example : ∀ (m : Mem) (p : W) (b : Byte) (xs : List Byte),
    Bytes m p (b::xs) ↔ (m p = b ∧ Bytes m (p+1) xs) :=
  fun m p b xs => Iff.refl (Bytes m p (b::xs))
