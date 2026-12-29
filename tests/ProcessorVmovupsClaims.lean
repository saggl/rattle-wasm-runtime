-- SPDX-License-Identifier: Apache-2.0
-- Expanded statements protect VEX widths, lane clearing and unaligned effects.
import ProcessorVmovups
open Isa Isa.Core Isa.X86 Isa.X86.Dec ProcessorVmovups

example : ∀ p ∈ [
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
  ([0xc5,0xf9,0x10,0x07], vI .vmovupd [.v 0 128, .mem { base := some 7 }])], decode p.1 = some (p.2, p.1.length) :=
  @decoded

example : ∀ bs ∈ [
  [0xc5], [0xc5,0xf8], [0xc5,0xf8,0x10], [0xc4,0x41], [0xc4,0x41,0x78,0x11],
  [0xc5,0xfc,0x10,0x44], [0xc5,0xfc,0x10,0x44,0x24],
  [0xc5,0xfc,0x11,0x05,0x01,0x00,0x00],
  [0xc5,0xf0,0x10,0xc1], [0xc4,0xe1,0x70,0x11,0xc1],
  [0xf0,0xc5,0xf8,0x10,0x07], [0x66,0xc5,0xf8,0x10,0x07],
  [0xc5,0xfa,0x10,0x07]], decode bs = none :=
  @rejects

example : ∀ (d : Fin 16) (wide : Bool) (m : MemOp) (_nb : m.bcast = false),
    sem (vI .vmovups [.v d (if wide then 256 else 128), .mem m]) = some
      ({ acc := some { addr := m.addr, size := if wide then 32 else 16, align := 1, load := true },
         sets := [(Loc.v d 0, .m 0), (Loc.v d 1, .m 1),
                  (Loc.v d 2, if wide then .m 2 else .c 0), (Loc.v d 3, if wide then .m 3 else .c 0),
                  (Loc.v d 4, .c 0), (Loc.v d 5, .c 0), (Loc.v d 6, .c 0), (Loc.v d 7, .c 0)] } : Micro) :=
  @load_effect

example : ∀ (a : Fin 16) (wide : Bool) (m : MemOp) (_nb : m.bcast = false),
    sem (vI .vmovups [.mem m, .v a (if wide then 256 else 128)]) = some
      ({ acc := some { addr := m.addr, size := if wide then 32 else 16, align := 1, load := false,
                        store := [.reg (Loc.v a 0), .reg (Loc.v a 1)] ++
                        (if wide then [.reg (Loc.v a 2), .reg (Loc.v a 3)] else []) } } : Micro) :=
  @store_effect

example : ∀ (d a : Fin 16) (wide : Bool),
    sem (vI .vmovups [.v d (if wide then 256 else 128), .v a (if wide then 256 else 128)]) = some
      ({ sets := [(Loc.v d 0, .reg (Loc.v a 0)), (Loc.v d 1, .reg (Loc.v a 1)),
                  (Loc.v d 2, if wide then .reg (Loc.v a 2) else .c 0),
                  (Loc.v d 3, if wide then .reg (Loc.v a 3) else .c 0),
                  (Loc.v d 4, .c 0), (Loc.v d 5, .c 0), (Loc.v d 6, .c 0), (Loc.v d 7, .c 0)] } : Micro) :=
  @register_effect
