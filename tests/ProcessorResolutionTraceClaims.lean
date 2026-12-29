-- SPDX-License-Identifier: Apache-2.0
-- Expanded native result and read footprint; layout definitions are also
-- protected by ProcessorResolutionClaims.
import ProcessorResolution
open Isa Isa.Core ProcessorResolution
attribute [local irreducible] Mem.word RuntimeResolution.func_addr

example : ∀ (base : W) (s : State) (xs : List (W × W)) (u : Nat → Loc → W)
    (_loaded : (ProcessorRun.image bs).In base s.mem)
    (_pc : s.rip = base) (_data : Layout s xs),
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out, es) ∧
      out.rip = base+65 ∧ out.mem = s.mem ∧
      ((out.reg 7).toNat, (out.reg 1).toNat) =
        RuntimeResolution.func_addr (s.reg 13).toNat
          (xs.map fun p => (p.1.toNat,p.2.toNat)) (s.reg 5).toNat ∧
      (∀ l, l ∉ [0,1,2,6,7,11,16,17,18,19] → out.reg l = s.reg l) ∧
      ∀ e ∈ es, (e.isStore = false ∧ (e.size = 0 ∨ e.size = 8 ∧ e.addr ∈
        [s.reg 4+16, s.reg 4+112, position s+120, position s+136,
          (s.reg 5 <<< 1)*8+table s, (s.reg 5 <<< 1)*8+table s+8])) ∧ (e.rip-base).toNat < 65 :=
  @traced_resolves
