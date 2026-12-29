-- SPDX-License-Identifier: Apache-2.0
-- Expanded relocation semantics and Sail setup boundary.
import SailRelocate
open Isa Isa.Core
attribute [local irreducible] Relocate.applyRows BitVec.ofNat SailX86.Has SailX86.Setup.can

example : ∀ (s : State) (base lo hi : Nat) (rows : List (Nat × Nat)) (T : SailX86.Setup) (σ : SailX86.St)
    (_loaded : (ProcessorRun.image (relocation.map (BitVec.ofNat 8))).In
      (BitVec.ofNat 64 base + BitVec.ofNat 64 Relocate.entry) s.mem)
    (_pc : s.rip = BitVec.ofNat 64 base + BitVec.ofNat 64 Relocate.entry)
    (_valid : Relocate.table (fun a => s.mem (BitVec.ofNat 64 a)) lo hi (base+Relocate.first) rows)
    (_count : Relocate.first + 24 * rows.length = Relocate.stop)
    (_separate : Relocate.entry + relocation.length ≤ lo) (_ordered : lo ≤ hi) (_fits : base+hi ≤ 2^64)
    (_relation : SailX86.Rel T s σ)
    (_pages : ∀ k < 55+14, T.can (·.r) ((BitVec.ofNat 64 base + BitVec.ofNat 64 Relocate.entry) + BitVec.ofNat 64 k) ∧
      T.can (·.x) ((BitVec.ofNat 64 base + BitVec.ofNat 64 Relocate.entry) + BitVec.ofNat 64 k))
    (_features : ∀ a, (a-(BitVec.ofNat 64 base + BitVec.ofNat 64 Relocate.entry)).toNat < 55 → SailX86.Has σ s.mem a)
    (_table : ∀ a, base+Relocate.first ≤ a.toNat → a.toNat < base+Relocate.stop → T.can (·.r) a)
    (_writable : ∀ a, base+lo ≤ a.toNat → a.toNat < base+hi → T.can (·.w) a),
    ∃ τ out es, SailX86.Goes T Observer.standard (ProcessorRun.image (relocation.map (BitVec.ofNat 8))) (BitVec.ofNat 64 base + BitVec.ofNat 64 Relocate.entry) s.mem
      (fun e => ((e.isStore = true → base+lo ≤ e.addr.toNat ∧ e.addr.toNat + e.size ≤ base+hi) ∧
        (e.isStore = false → e.size = 0 ∨
          ((BitVec.ofNat 64 base).toNat+Relocate.first ≤ e.addr.toNat ∧
            e.addr.toNat+e.size ≤ (BitVec.ofNat 64 base).toNat+Relocate.stop)))) s σ es out τ ∧
      SailX86.Rel T out τ ∧
      out.mem = (fun a => Relocate.applyRows base (fun b => s.mem (BitVec.ofNat 64 b)) rows a.toNat) ∧
      (∀ a : W, a.toNat < base+lo ∨ base+hi ≤ a.toNat → out.mem a = s.mem a) ∧
      (∀ l, l ∈ [2,4,5,8,9,10,11,12,13,14,15] → out.reg l = s.reg l) ∧
      out.reg 3 = BitVec.ofNat 64 base ∧
      out.reg 6 = BitVec.ofNat 64 (base+Relocate.stop) ∧
      out.reg 7 = BitVec.ofNat 64 (base+Relocate.stop) ∧
      out.rip = (BitVec.ofNat 64 base + BitVec.ofNat 64 Relocate.entry) + 55 :=
  @SailRelocate.result
