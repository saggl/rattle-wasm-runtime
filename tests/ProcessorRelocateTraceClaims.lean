-- SPDX-License-Identifier: Apache-2.0
-- Expanded relocation result, read/write bounds and instruction-image membership.
import ProcessorRelocate

open Isa Isa.Core
attribute [local irreducible] runM Relocate.applyRows BitVec.ofNat

example : ∀ (s : State) (base lo hi : Nat) (rows : List (Nat × Nat))
    (_loaded : (ProcessorRun.image (relocation.map (BitVec.ofNat 8))).In
      (BitVec.ofNat 64 base + BitVec.ofNat 64 Relocate.entry) s.mem)
    (_pc : s.rip = BitVec.ofNat 64 base + BitVec.ofNat 64 Relocate.entry)
    (_valid : Relocate.table (fun a => s.mem (BitVec.ofNat 64 a)) lo hi (base+Relocate.first) rows)
    (_count : Relocate.first + 24 * rows.length = Relocate.stop)
    (_separate : Relocate.entry + relocation.length ≤ lo) (_ordered : lo ≤ hi) (_fits : base+hi ≤ 2^64)
    (u : Nat → Loc → W),
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out, es) ∧
      out.mem = (fun a => Relocate.applyRows base (fun b => s.mem (BitVec.ofNat 64 b)) rows a.toNat) ∧
      (∀ a : W, a.toNat < base+lo ∨ base+hi ≤ a.toNat → out.mem a = s.mem a) ∧
      (∀ l, l ∈ [2,4,5,8,9,10,11,12,13,14,15] → out.reg l = s.reg l) ∧
      out.reg 3 = BitVec.ofNat 64 base ∧
      out.reg 6 = BitVec.ofNat 64 (base+Relocate.stop) ∧
      out.reg 7 = BitVec.ofNat 64 (base+Relocate.stop) ∧
      out.rip = (BitVec.ofNat 64 base + BitVec.ofNat 64 Relocate.entry) + 55 ∧
      ∀ e ∈ es, ((e.isStore = true → base+lo ≤ e.addr.toNat ∧ e.addr.toNat + e.size ≤ base+hi) ∧
        (e.isStore = false → e.size = 0 ∨
          ((BitVec.ofNat 64 base).toNat+Relocate.first ≤ e.addr.toNat ∧
            e.addr.toNat+e.size ≤ (BitVec.ofNat 64 base).toNat+Relocate.stop))) ∧
        (e.rip-(BitVec.ofNat 64 base + BitVec.ofNat 64 Relocate.entry)).toNat < 55 :=
  @ProcessorRelocate.traced
