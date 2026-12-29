-- SPDX-License-Identifier: Apache-2.0
-- Expanded native result and read footprint; layout definitions are also
-- protected by ProcessorGlobalClaims.
import SailGlobal
open Isa Isa.Core ProcessorGlobal
attribute [local irreducible] Mem.word RuntimeGlobal.read_global SailX86.Has SailX86.Setup.can

example : ∀ (base : W) (s : State) (rs : List (W × Nat × Bool)) (vs : List W)
    (_loaded : (ProcessorRun.image bs).In base s.mem)
    (_pc : s.rip = base) (_data : Layout s rs vs)
    (_codeRoom : base.toNat + 71 + 14 ≤ 2^21)
    (_readRoom : ∀ a ∈ addresses s, a.toNat+8 ≤ 2^22)
    (_flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (_mxcsr : (s.reg Loc.mxcsr).toNat < 2^16),
    ∃ T σ τ out es, SailX86.Rel T s σ ∧
      (∀ k < 71+14, T.can (·.r) (base + BitVec.ofNat 64 k) ∧ T.can (·.x) (base + BitVec.ofNat 64 k)) ∧
      SailX86.Goes T Observer.standard (ProcessorRun.image bs) base s.mem
        (fun e => e.isStore = false ∧ (e.size = 0 ∨ e.size = 8 ∧ e.addr ∈
        [s.reg 4+16, s.reg 4+112, position s+144, position s+160,
          s.reg 3+32, s.reg 3+48, (s.reg 5 <<< 1)*8+refs s, selected s*8+values s])) s σ es out τ ∧
      SailX86.Rel T out τ ∧ ((out.rip, (out.reg 13).toNat) =
        (match RuntimeGlobal.read_global (rs.map fun g => (g.1.toNat,g.2))
          (vs.map BitVec.toNat) (s.reg 5).toNat with
        | none => (base+71, (s.reg 13).toNat)
        | some x => (base+233, x)) ∧ out.mem = s.mem ∧
      (∀ l, l ∉ [0,1,2,5,6,7,11,13,16,17,18,19] → out.reg l = s.reg l)) :=
  @SailGlobal.hosted
