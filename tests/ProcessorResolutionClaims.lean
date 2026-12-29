-- SPDX-License-Identifier: Apache-2.0
import ProcessorResolution
open Isa Isa.Core ProcessorResolution
attribute [local irreducible] Mem.word RuntimeResolution.func_addr

example : @answer = fun (s : State) =>
    if (s.reg 5).toNat < (s.mem.word (position s+136) 8 0).toNat then
      let slot : W := (s.reg 5 <<< 1)*8+s.mem.word (position s+120) 8 0
      (s.mem.word slot 8 0, s.mem.word (slot+8) 8 0)
    else (s.reg 13, s.reg 5-s.mem.word (position s+136) 8 0) :=
  @Eq.refl (State → W × W) answer

example : @position = fun (s : State) => s.mem.word (s.reg 4+112) 8 0 * 8 + s.mem.word (s.reg 4+16) 8 0 :=
  @Eq.refl (State → W) position

example : ∀ (s : State) (xs : List (W × W)), xs.length < 2^64 →
    count s = BitVec.ofNat 64 xs.length →
    (∀ i p, xs[i]? = some p →
      s.mem.word (table s + BitVec.ofNat 64 (16*i)) 8 0 = p.1 ∧
      s.mem.word (table s + BitVec.ofNat 64 (16*i) + 8) 8 0 = p.2) → Layout s xs :=
  @ProcessorResolution.Layout.mk

example : ∀ (base : W) (s : State) (xs : List (W × W)) (u : Nat → Loc → W)
    (_loaded : (ProcessorRun.image bs).In base s.mem) (_pc : s.rip = base) (_data : Layout s xs),
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out, es) ∧
      out.rip = base+65 ∧ out.mem = s.mem ∧
      ((out.reg 7).toNat, (out.reg 1).toNat) =
        RuntimeResolution.func_addr (s.reg 13).toNat
          (xs.map fun p => (p.1.toNat,p.2.toNat)) (s.reg 5).toNat ∧
      (∀ l, l ∉ [0,1,2,6,7,11,16,17,18,19] → out.reg l = s.reg l) ∧
      ∀ e ∈ es, e.isStore = false :=
  @resolves
