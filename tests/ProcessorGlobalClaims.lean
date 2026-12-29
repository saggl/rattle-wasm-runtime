-- SPDX-License-Identifier: Apache-2.0
import ProcessorGlobal
open Isa Isa.Core ProcessorGlobal
attribute [local irreducible] Mem.word RuntimeGlobal.read_global

example : @answer = fun (s : State) =>
    if (s.reg 5).toNat < (s.mem.word (position s+160) 8 0).toNat then
      let j := s.mem.word ((s.reg 5 <<< 1)*8+s.mem.word (position s+144) 8 0) 8 0
      if j.toNat < (s.mem.word (s.reg 3+48) 8 0).toNat then
        some (s.mem.word (j*8+s.mem.word (s.reg 3+32) 8 0) 8 0)
      else none
    else none :=
  @Eq.refl (State → Option W) answer

example : @position = fun (s : State) => s.mem.word (s.reg 4+112) 8 0 * 8 + s.mem.word (s.reg 4+16) 8 0 :=
  @Eq.refl (State → W) position

example : ∀ (s : State) (rs : List (W × Nat × Bool)) (vs : List W),
    rs.length < 2^64 → count s = BitVec.ofNat 64 rs.length →
    (∀ i g, rs[i]? = some g →
      s.mem.word (refs s + BitVec.ofNat 64 (16*i)) 8 0 = g.1) →
    vs.length < 2^64 → size s = BitVec.ofNat 64 vs.length →
    (∀ i x, vs[i]? = some x →
      s.mem.word (values s + BitVec.ofNat 64 (8*i)) 8 0 = x) → Layout s rs vs :=
  @ProcessorGlobal.Layout.mk

example : ∀ (base : W) (s : State) (rs : List (W × Nat × Bool)) (vs : List W)
    (u : Nat → Loc → W) (_loaded : (ProcessorRun.image bs).In base s.mem)
    (_pc : s.rip = base) (_data : Layout s rs vs),
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out, es) ∧
      (out.rip, (out.reg 13).toNat) =
        (match RuntimeGlobal.read_global (rs.map fun g => (g.1.toNat, g.2))
          (vs.map BitVec.toNat) (s.reg 5).toNat with
        | none => (base+71, (s.reg 13).toNat)
        | some x => (base+233, x)) ∧ out.mem = s.mem ∧
      (∀ l, l ∉ [0,1,2,5,6,7,11,13,16,17,18,19] → out.reg l = s.reg l) ∧
      ∀ e ∈ es, e.isStore = false :=
  @reads
