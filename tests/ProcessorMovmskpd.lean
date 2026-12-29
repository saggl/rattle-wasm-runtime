-- SPDX-License-Identifier: Apache-2.0
import Isa.X86.Decode
import Isa.Sem
open Isa Isa.Core Isa.X86 Isa.X86.Dec
namespace ProcessorMovmskpd
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def examples : List (Bytes × Instr) := [
  ([0xc4,0xc1,0x7d,0x50,0xc7], vI .vmovmskpd [.r 0 32, .v 15 256]),
  ([0xc5,0xf9,0x50,0xc1], vI .vmovmskpd [.r 0 32, .v 1 128]),
  ([0xc5,0xfd,0x50,0xff], vI .vmovmskpd [.r 7 32, .v 7 256]),
  ([0xc4,0x41,0x7d,0x50,0xf9], vI .vmovmskpd [.r 15 32, .v 9 256]),
  ([0xc4,0xe1,0xf9,0x50,0xc1], vI .vmovmskpd [.r 0 32, .v 1 128]),
  ([0xc5,0x79,0x50,0xc3], vI .vmovmskpd [.r 8 32, .v 3 128]),
  ([0xc5,0xfc,0x50,0xc1], vI .vmovmskps [.r 0 32, .v 1 256])]

theorem decoded : ∀ p ∈ examples, decode p.1 = some (p.2, p.1.length) := by decide +kernel

def rejected : List Bytes := [
  [0xc5], [0xc5,0xf9], [0xc5,0xf9,0x50], [0xc4,0xc1,0x7d,0x50],
  [0xc5,0xf9,0x50,0x01], [0xc5,0xfd,0x50,0x44,0x24,0x01],
  [0xc5,0xe9,0x50,0xc1], [0xc5,0xfa,0x50,0xc1], [0xc5,0xfb,0x50,0xc1],
  [0xf0,0xc5,0xf9,0x50,0xc1], [0x66,0xc5,0xf9,0x50,0xc1]]

theorem rejects : ∀ bs ∈ rejected, decode bs = none := by decide +kernel

-- Only the destination general register changes. The two/four sign bits
-- fill its low bits; all remaining bits are zero, with no vector/flag writes.
theorem effect (d a : Fin 16) (wide : Bool) :
    sem (vI .vmovmskpd [.r d 32, .v a (if wide then 256 else 128)]) = some
      ({ sets := [(d, if wide then
          .or ((((E.reg (Loc.v a 0)).ext 63 1).ext 0 1).shl 0)
            (.or ((((E.reg (Loc.v a 1)).ext 63 1).ext 0 1).shl 1)
              (.or ((((E.reg (Loc.v a 2)).ext 63 1).ext 0 1).shl 2)
                   ((((E.reg (Loc.v a 3)).ext 63 1).ext 0 1).shl 3)))
        else .or ((((E.reg (Loc.v a 0)).ext 63 1).ext 0 1).shl 0)
                 ((((E.reg (Loc.v a 1)).ext 63 1).ext 0 1).shl 1))] } : Micro) := by
  cases wide <;> simp [vI, sem, Instr.effect, semV, Vec.signBits, d.isLt,
    Vec.bits, Vec.el, Vec.lane]
  all_goals exact ⟨rfl, rfl⟩

#print axioms decoded
#print axioms rejects
#print axioms effect
end ProcessorMovmskpd
