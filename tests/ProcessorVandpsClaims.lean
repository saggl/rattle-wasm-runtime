-- SPDX-License-Identifier: Apache-2.0
-- Expanded statements protect all three operands and the complete vector effect.
import ProcessorVandps
open Isa Isa.Core Isa.X86 Isa.X86.Dec ProcessorVandps

example : ∀ p ∈ [
  ([0xc5,0xdc,0x54,0xc3], vI .vandps [.v 0 256, .v 4 256, .v 3 256]),
  ([0xc5,0xf8,0x54,0xc1], vI .vandps [.v 0 128, .v 0 128, .v 1 128]),
  ([0xc5,0xf8,0x54,0xc0], vI .vandps [.v 0 128, .v 0 128, .v 0 128]),
  ([0xc5,0xec,0x54,0x4c,0x24,0x01], vI .vandps [.v 1 256, .v 2 256, .mem {base := some 4, disp := 1}]),
  ([0xc5,0xe8,0x54,0x07], vI .vandps [.v 0 128, .v 2 128, .mem {base := some 7}]),
  ([0xc4,0x01,0x74,0x54,0x7c,0xa5,0xf0], vI .vandps [.v 15 256, .v 1 256, .mem {base := some 13, index := some (12,4), disp := -16}]),
  ([0xc4,0xe1,0xf8,0x54,0xc1], vI .vandps [.v 0 128, .v 0 128, .v 1 128]),
  ([0xc4,0x41,0x30,0x54,0xf9], vI .vandps [.v 15 128, .v 9 128, .v 9 128]),
  ([0xc5,0xfc,0x54,0x05,0xfc,0xff,0xff,0xff], vI .vandps [.v 0 256, .v 0 256, .mem {rel := true, disp := -4}])], decode p.1 = some (p.2, p.1.length) :=
  @decoded

example : ∀ bs ∈ [
  [0xc5], [0xc5,0xf8], [0xc5,0xf8,0x54], [0xc4,0x41], [0xc4,0x41,0x30,0x54],
  [0xc5,0xfc,0x54,0x44], [0xc5,0xfc,0x54,0x44,0x24],
  [0xc5,0xfc,0x54,0x05,0x01,0x00,0x00],
  [0xf0,0xc5,0xf8,0x54,0xc1], [0x66,0xc5,0xf8,0x54,0x07],
  [0xc5,0xf9,0x54,0xc1], [0xc5,0xfa,0x54,0x07]], decode bs = none :=
  @rejects

example : ∀ (d a : Fin 16) (wide : Bool) (m : MemOp) (_nb : m.bcast = false),
    sem (vI .vandps [.v d (if wide then 256 else 128), .v a (if wide then 256 else 128), .mem m]) = some
      ({ acc := some {addr := m.addr, size := if wide then 32 else 16, align := 1, load := true},
         sets := [(Loc.v d 0, .and (.reg (Loc.v a 0)) (.m 0)),
                  (Loc.v d 1, .and (.reg (Loc.v a 1)) (.m 1)),
                  (Loc.v d 2, if wide then .and (.reg (Loc.v a 2)) (.m 2) else .c 0),
                  (Loc.v d 3, if wide then .and (.reg (Loc.v a 3)) (.m 3) else .c 0),
                  (Loc.v d 4, .c 0), (Loc.v d 5, .c 0), (Loc.v d 6, .c 0), (Loc.v d 7, .c 0)] } : Micro) :=
  @memory_effect

example : ∀ (d a b : Fin 16) (wide : Bool),
    sem (vI .vandps [.v d (if wide then 256 else 128), .v a (if wide then 256 else 128), .v b (if wide then 256 else 128)]) = some
      ({ sets := [(Loc.v d 0, .and (.reg (Loc.v a 0)) (.reg (Loc.v b 0))),
                  (Loc.v d 1, .and (.reg (Loc.v a 1)) (.reg (Loc.v b 1))),
                  (Loc.v d 2, if wide then .and (.reg (Loc.v a 2)) (.reg (Loc.v b 2)) else .c 0),
                  (Loc.v d 3, if wide then .and (.reg (Loc.v a 3)) (.reg (Loc.v b 3)) else .c 0),
                  (Loc.v d 4, .c 0), (Loc.v d 5, .c 0), (Loc.v d 6, .c 0), (Loc.v d 7, .c 0)] } : Micro) :=
  @register_effect
