-- SPDX-License-Identifier: Apache-2.0
import Isa.X86.Decode
import Isa.Sem
open Isa Isa.Core Isa.X86 Isa.X86.Dec
namespace ProcessorVmovups
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

-- Two- and three-byte VEX, both widths and directions, ignored W, extended
-- registers, unaligned addresses and the neighboring MOVUPD prefix.
def examples : List (Bytes × Instr) := [
  ([0xc5,0xf8,0x10,0x07], vI .vmovups [.v 0 128, .mem { base := some 7 }]),
  ([0xc5,0xfc,0x10,0x07], vI .vmovups [.v 0 256, .mem { base := some 7 }]),
  ([0xc5,0xf8,0x11,0x06], vI .vmovups [.mem { base := some 6 }, .v 0 128]),
  ([0xc5,0xfc,0x11,0x06], vI .vmovups [.mem { base := some 6 }, .v 0 256]),
  ([0xc5,0xf8,0x10,0xc1], vI .vmovups [.v 0 128, .v 1 128]),
  ([0xc5,0xfc,0x11,0xc1], vI .vmovups [.v 1 256, .v 0 256]),
  ([0xc5,0xf8,0x10,0xc0], vI .vmovups [.v 0 128, .v 0 128]),
  ([0xc4,0x41,0x78,0x10,0xf9], vI .vmovups [.v 15 128, .v 9 128]),
  ([0xc4,0x41,0x7c,0x11,0xf9], vI .vmovups [.v 9 256, .v 15 256]),
  ([0xc4,0xe1,0xf8,0x10,0xc1], vI .vmovups [.v 0 128, .v 1 128]),
  ([0xc4,0x01,0xfc,0x10,0x7c,0xa5,0xf0],
    vI .vmovups [.v 15 256, .mem { base := some 13, index := some (12,4), disp := -16 }]),
  ([0xc4,0x01,0xf8,0x11,0x7c,0xa5,0x01],
    vI .vmovups [.mem { base := some 13, index := some (12,4), disp := 1 }, .v 15 128]),
  ([0xc5,0xfc,0x10,0x44,0x24,0x01], vI .vmovups [.v 0 256, .mem { base := some 4, disp := 1 }]),
  ([0xc5,0xf8,0x10,0x05,0xfc,0xff,0xff,0xff], vI .vmovups [.v 0 128, .mem { rel := true, disp := -4 }]),
  ([0xc5,0xfc,0x11,0x05,0x01,0x00,0x00,0x00], vI .vmovups [.mem { rel := true, disp := 1 }, .v 0 256]),
  ([0xc5,0xf9,0x10,0x07], vI .vmovupd [.v 0 128, .mem { base := some 7 }])]

theorem decoded : ∀ p ∈ examples, decode p.1 = some (p.2, p.1.length) := by decide +kernel

-- Truncations, reserved vvvv, legacy prefixes and unsupported scalar forms.
def rejected : List Bytes := [
  [0xc5], [0xc5,0xf8], [0xc5,0xf8,0x10], [0xc4,0x41], [0xc4,0x41,0x78,0x11],
  [0xc5,0xfc,0x10,0x44], [0xc5,0xfc,0x10,0x44,0x24],
  [0xc5,0xfc,0x11,0x05,0x01,0x00,0x00],
  [0xc5,0xf0,0x10,0xc1], [0xc4,0xe1,0x70,0x11,0xc1],
  [0xf0,0xc5,0xf8,0x10,0x07], [0x66,0xc5,0xf8,0x10,0x07],
  [0xc5,0xfa,0x10,0x07]]

theorem rejects : ∀ bs ∈ rejected, decode bs = none := by decide +kernel

-- VEX writes clear all lanes above the selected 128- or 256-bit width. These
-- full effects also protect alignment, transfer size and absence of flag writes.
theorem load_effect (d : Fin 16) (wide : Bool) (m : MemOp) (nb : m.bcast = false) :
    sem (vI .vmovups [.v d (if wide then 256 else 128), .mem m]) = some
      ({ acc := some { addr := m.addr, size := if wide then 32 else 16, align := 1, load := true },
         sets := [(Loc.v d 0, .m 0), (Loc.v d 1, .m 1),
                  (Loc.v d 2, if wide then .m 2 else .c 0), (Loc.v d 3, if wide then .m 3 else .c 0),
                  (Loc.v d 4, .c 0), (Loc.v d 5, .c 0), (Loc.v d 6, .c 0), (Loc.v d 7, .c 0)] } : Micro) := by
  have hd : d.val < 32 := Nat.lt_trans d.isLt (by decide)
  cases wide <;> simp [vI, sem, Instr.effect, semV, Vec.move, Vec.bitW, Vec.isBcast,
    Vec.memOf, Vec.un, Vec.same, Vec.vec, Vec.load, Vec.el, Vec.lane, nb, hd] <;> exact ⟨rfl, rfl⟩

theorem store_effect (a : Fin 16) (wide : Bool) (m : MemOp) (nb : m.bcast = false) :
    sem (vI .vmovups [.mem m, .v a (if wide then 256 else 128)]) = some
      ({ acc := some { addr := m.addr, size := if wide then 32 else 16, align := 1, load := false,
                        store := [.reg (Loc.v a 0), .reg (Loc.v a 1)] ++
                        (if wide then [.reg (Loc.v a 2), .reg (Loc.v a 3)] else []) } } : Micro) := by
  have ha : a.val < 32 := Nat.lt_trans a.isLt (by decide)
  cases wide <;> simp [vI, sem, Instr.effect, semV, Vec.move, Vec.bitW, Vec.isBcast,
    Vec.memOf, Vec.same, Vec.store, nb, ha] <;> exact ⟨rfl, rfl⟩

theorem register_effect (d a : Fin 16) (wide : Bool) :
    sem (vI .vmovups [.v d (if wide then 256 else 128), .v a (if wide then 256 else 128)]) = some
      ({ sets := [(Loc.v d 0, .reg (Loc.v a 0)), (Loc.v d 1, .reg (Loc.v a 1)),
                  (Loc.v d 2, if wide then .reg (Loc.v a 2) else .c 0),
                  (Loc.v d 3, if wide then .reg (Loc.v a 3) else .c 0),
                  (Loc.v d 4, .c 0), (Loc.v d 5, .c 0), (Loc.v d 6, .c 0), (Loc.v d 7, .c 0)] } : Micro) := by
  have hd : d.val < 32 := Nat.lt_trans d.isLt (by decide)
  have ha : a.val < 32 := Nat.lt_trans a.isLt (by decide)
  cases wide <;> simp [vI, sem, Instr.effect, semV, Vec.move, Vec.bitW, Vec.isBcast,
    Vec.memOf, Vec.un, Vec.same, Vec.vec, Vec.load, hd, ha] <;> exact ⟨rfl, rfl⟩

#print axioms decoded
#print axioms rejects
#print axioms load_effect
#print axioms store_effect
#print axioms register_effect
end ProcessorVmovups
