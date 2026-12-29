-- SPDX-License-Identifier: Apache-2.0
import Isa.X86.Decode
import Isa.Sem
open Isa Isa.Core Isa.X86 Isa.X86.Dec
namespace ProcessorVandps
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

-- Distinct and aliased sources, VEX extension fields, both widths and unaligned addresses.
def examples : List (Bytes × Instr) := [
  ([0xc5,0xdc,0x54,0xc3], vI .vandps [.v 0 256, .v 4 256, .v 3 256]),
  ([0xc5,0xf8,0x54,0xc1], vI .vandps [.v 0 128, .v 0 128, .v 1 128]),
  ([0xc5,0xf8,0x54,0xc0], vI .vandps [.v 0 128, .v 0 128, .v 0 128]),
  ([0xc5,0xec,0x54,0x4c,0x24,0x01], vI .vandps [.v 1 256, .v 2 256, .mem {base := some 4, disp := 1}]),
  ([0xc5,0xe8,0x54,0x07], vI .vandps [.v 0 128, .v 2 128, .mem {base := some 7}]),
  ([0xc4,0x01,0x74,0x54,0x7c,0xa5,0xf0], vI .vandps [.v 15 256, .v 1 256, .mem {base := some 13, index := some (12,4), disp := -16}]),
  ([0xc4,0xe1,0xf8,0x54,0xc1], vI .vandps [.v 0 128, .v 0 128, .v 1 128]),
  ([0xc4,0x41,0x30,0x54,0xf9], vI .vandps [.v 15 128, .v 9 128, .v 9 128]),
  ([0xc5,0xfc,0x54,0x05,0xfc,0xff,0xff,0xff], vI .vandps [.v 0 256, .v 0 256, .mem {rel := true, disp := -4}])]

theorem decoded : ∀ p ∈ examples, decode p.1 = some (p.2, p.1.length) := by decide +kernel

def rejected : List Bytes := [
  [0xc5], [0xc5,0xf8], [0xc5,0xf8,0x54], [0xc4,0x41], [0xc4,0x41,0x30,0x54],
  [0xc5,0xfc,0x54,0x44], [0xc5,0xfc,0x54,0x44,0x24],
  [0xc5,0xfc,0x54,0x05,0x01,0x00,0x00],
  [0xf0,0xc5,0xf8,0x54,0xc1], [0x66,0xc5,0xf8,0x54,0x07],
  [0xc5,0xf9,0x54,0xc1], [0xc5,0xfa,0x54,0x07]]

theorem rejects : ∀ bs ∈ rejected, decode bs = none := by decide +kernel

-- Complete effects: bitwise results, upper-lane clearing, and no flag writes.
theorem memory_effect (d a : Fin 16) (wide : Bool) (m : MemOp) (nb : m.bcast = false) :
    sem (vI .vandps [.v d (if wide then 256 else 128), .v a (if wide then 256 else 128), .mem m]) = some
      ({ acc := some {addr := m.addr, size := if wide then 32 else 16, align := 1, load := true},
         sets := [(Loc.v d 0, .and (.reg (Loc.v a 0)) (.m 0)),
                  (Loc.v d 1, .and (.reg (Loc.v a 1)) (.m 1)),
                  (Loc.v d 2, if wide then .and (.reg (Loc.v a 2)) (.m 2) else .c 0),
                  (Loc.v d 3, if wide then .and (.reg (Loc.v a 3)) (.m 3) else .c 0),
                  (Loc.v d 4, .c 0), (Loc.v d 5, .c 0), (Loc.v d 6, .c 0), (Loc.v d 7, .c 0)] } : Micro) := by
  have hd : d.val < 32 := Nat.lt_trans d.isLt (by decide)
  have ha : a.val < 32 := Nat.lt_trans a.isLt (by decide)
  cases wide <;> simp [vI, sem, Instr.effect, semV, Vec.map2, Vec.bin, Vec.bitW, Vec.isBcast,
    Vec.memOf, Vec.same, Vec.vec, Vec.load, Vec.el, Vec.lane, nb, hd, ha] <;> exact ⟨rfl, rfl⟩

theorem register_effect (d a b : Fin 16) (wide : Bool) :
    sem (vI .vandps [.v d (if wide then 256 else 128), .v a (if wide then 256 else 128), .v b (if wide then 256 else 128)]) = some
      ({ sets := [(Loc.v d 0, .and (.reg (Loc.v a 0)) (.reg (Loc.v b 0))),
                  (Loc.v d 1, .and (.reg (Loc.v a 1)) (.reg (Loc.v b 1))),
                  (Loc.v d 2, if wide then .and (.reg (Loc.v a 2)) (.reg (Loc.v b 2)) else .c 0),
                  (Loc.v d 3, if wide then .and (.reg (Loc.v a 3)) (.reg (Loc.v b 3)) else .c 0),
                  (Loc.v d 4, .c 0), (Loc.v d 5, .c 0), (Loc.v d 6, .c 0), (Loc.v d 7, .c 0)] } : Micro) := by
  have hd : d.val < 32 := Nat.lt_trans d.isLt (by decide)
  have ha : a.val < 32 := Nat.lt_trans a.isLt (by decide)
  have hb : b.val < 32 := Nat.lt_trans b.isLt (by decide)
  cases wide <;> simp [vI, sem, Instr.effect, semV, Vec.map2, Vec.bin, Vec.bitW, Vec.isBcast,
    Vec.memOf, Vec.same, Vec.vec, Vec.load, hd, ha, hb] <;> exact ⟨rfl, rfl⟩

#print axioms decoded
#print axioms rejects
#print axioms memory_effect
#print axioms register_effect
end ProcessorVandps
