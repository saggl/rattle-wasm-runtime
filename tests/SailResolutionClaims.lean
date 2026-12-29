-- SPDX-License-Identifier: Apache-2.0
-- Expanded native result and read footprint; layout definitions are also
-- protected by ProcessorResolutionClaims.
import SailResolution
open Isa Isa.Core ProcessorResolution
attribute [local irreducible] Mem.word RuntimeResolution.func_addr SailX86.Has SailX86.Setup.can

example : ∀ (base : W) (s : State) (xs : List (W × W)) (T : SailX86.Setup) (σ : SailX86.St)
    (_loaded : (ProcessorRun.image bs).In base s.mem)
    (_pc : s.rip = base) (_data : Layout s xs)
    (_relation : SailX86.Rel T s σ)
    (_pages : ∀ k < 65+14, T.can (·.r) (base + BitVec.ofNat 64 k) ∧ T.can (·.x) (base + BitVec.ofNat 64 k))
    (_features : ∀ a, (a-base).toNat < 65 → SailX86.Has σ s.mem a)
    (_reads : ∀ a ∈ addresses s, ∀ j < 8, T.can (·.r) (a + BitVec.ofNat 64 j)),
    ∃ τ out es, SailX86.Goes T Observer.standard (ProcessorRun.image bs) base s.mem
      (fun e => e.isStore = false ∧ (e.size = 0 ∨ e.size = 8 ∧ e.addr ∈
        [s.reg 4+16, s.reg 4+112, position s+120, position s+136,
          (s.reg 5 <<< 1)*8+table s, (s.reg 5 <<< 1)*8+table s+8])) s σ es out τ ∧
      SailX86.Rel T out τ ∧ (out.rip = base+65 ∧ out.mem = s.mem ∧
      ((out.reg 7).toNat, (out.reg 1).toNat) =
        RuntimeResolution.func_addr (s.reg 13).toNat
          (xs.map fun p => (p.1.toNat,p.2.toNat)) (s.reg 5).toNat ∧
      (∀ l, l ∉ [0,1,2,6,7,11,16,17,18,19] → out.reg l = s.reg l)) :=
  @SailResolution.result
