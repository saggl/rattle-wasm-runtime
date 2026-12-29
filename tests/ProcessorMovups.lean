-- SPDX-License-Identifier: Apache-2.0
import Isa.X86.Decode
import Isa.Sem
open Isa Isa.Core Isa.X86 Isa.X86.Dec
namespace ProcessorMovups
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

-- Both opcode directions, register aliases, REX extensions, and the addressing
-- forms used by native blocks. General decoding correspondence is proved in Sail.
def examples : List (Bytes × Instr) := [
  ([0x0f,0x10,0x07], vI .movups [.v 0 128, .mem { base := some 7 }]),
  ([0x0f,0x11,0x06], vI .movups [.mem { base := some 6 }, .v 0 128]),
  ([0x0f,0x10,0xc1], vI .movups [.v 0 128, .v 1 128]),
  ([0x0f,0x11,0xc1], vI .movups [.v 1 128, .v 0 128]),
  ([0x0f,0x10,0xc0], vI .movups [.v 0 128, .v 0 128]),
  ([0x45,0x0f,0x10,0xf9], vI .movups [.v 15 128, .v 9 128]),
  ([0x45,0x0f,0x11,0xf9], vI .movups [.v 9 128, .v 15 128]),
  ([0x4f,0x0f,0x10,0x7c,0xa5,0xf0],
    vI .movups [.v 15 128, .mem { base := some 13, index := some (12,4), disp := -16 }]),
  ([0x4f,0x0f,0x11,0x7c,0xa5,0x01],
    vI .movups [.mem { base := some 13, index := some (12,4), disp := 1 }, .v 15 128]),
  ([0x0f,0x10,0x44,0x24,0x01], vI .movups [.v 0 128, .mem { base := some 4, disp := 1 }]),
  ([0x0f,0x11,0x85,0x78,0x56,0x34,0x12],
    vI .movups [.mem { base := some 5, disp := 0x12345678 }, .v 0 128]),
  ([0x0f,0x10,0x05,0xfc,0xff,0xff,0xff], vI .movups [.v 0 128, .mem { rel := true, disp := -4 }]),
  ([0x0f,0x11,0x05,0x01,0x00,0x00,0x00], vI .movups [.mem { rel := true, disp := 1 }, .v 0 128]),
  ([0x0f,0x10,0x04,0x25,0x01,0x00,0x00,0x00], vI .movups [.v 0 128, .mem { disp := 1 }])]

theorem decoded : ∀ p ∈ examples, decode p.1 = some (p.2, p.1.length) := by decide +kernel

-- A truncated instruction must not borrow zero bytes from getD. LOCK, address
-- overrides and mandatory-prefix scalar/double variants are outside these rows.
def rejected : List Bytes := [
  [0x0f], [0x0f,0x10], [0x0f,0x11], [0x45,0x0f,0x10],
  [0x0f,0x10,0x44], [0x0f,0x10,0x44,0x24],
  [0x0f,0x11,0x05,0x01,0x00,0x00],
  [0xf0,0x0f,0x10,0xc1], [0xf0,0x0f,0x11,0x06],
  [0x67,0x0f,0x10,0x07], [0x66,0x0f,0x10,0x07],
  [0xf2,0x0f,0x10,0x07], [0xf3,0x0f,0x11,0x06]]

theorem rejects : ∀ bs ∈ rejected, decode bs = none := by decide +kernel

-- Entire micro-effects: unaligned 16-byte access, no flags, jumps, undefined
-- values or extra writes. Legacy SSE preserves every lane above the low 128 bits.
theorem load_effect (d : Fin 16) (m : MemOp) (nb : m.bcast = false) :
    sem (vI .movups [.v d 128, .mem m]) = some
      ({ acc := some { addr := m.addr, size := 16, align := 1, load := true },
         sets := [(Loc.v d 0, .m 0), (Loc.v d 1, .m 1)] } : Micro) := by
  simp [vI, sem, Instr.effect, semV, Vec.sseMove, Vec.same, Vec.load, Vec.memOf, Vec.lane, nb]
  rfl

theorem store_effect (a : Fin 16) (m : MemOp) (nb : m.bcast = false) :
    sem (vI .movups [.mem m, .v a 128]) = some
      ({ acc := some { addr := m.addr, size := 16, align := 1, load := false, store := [.reg (Loc.v a 0), .reg (Loc.v a 1)] } } : Micro) := by
  simp [vI, sem, Instr.effect, semV, Vec.sseMove, Vec.store, Vec.lane, nb]
  exact ⟨rfl, rfl⟩

theorem register_effect (d a : Fin 16) :
    sem (vI .movups [.v d 128, .v a 128]) = some
      ({ sets := [(Loc.v d 0, .reg (Loc.v a 0)),
                  (Loc.v d 1, .reg (Loc.v a 1))] } : Micro) := by
  have ha : a.val < 32 := Nat.lt_trans a.isLt (by decide)
  simp [vI, sem, Instr.effect, semV, Vec.sseMove, Vec.same, Vec.load, Vec.memOf, Vec.lane, ha]
  rfl

#print axioms decoded
#print axioms rejects
#print axioms load_effect
#print axioms store_effect
#print axioms register_effect
end ProcessorMovups
