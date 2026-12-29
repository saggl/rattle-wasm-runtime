-- SPDX-License-Identifier: Apache-2.0
import Isa.X86.Decode
import Isa.Sem
open Isa Isa.Core Isa.X86 Isa.X86.Dec
namespace ProcessorTzcnt
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def examples : List (Bytes × Instr) := [
  ([0xf3,0x48,0x0f,0xbc,0xc9], sI .tzcnt [.r 1 64, .r 1 64]),
  ([0xf3,0x48,0x0f,0xbc,0xc1], sI .tzcnt [.r 0 64, .r 1 64]),
  ([0xf3,0x4d,0x0f,0xbc,0xf9], sI .tzcnt [.r 15 64, .r 9 64]),
  ([0xf3,0x49,0x0f,0xbc,0xc0], sI .tzcnt [.r 0 64, .r 8 64]),
  ([0xf3,0x4c,0x0f,0xbc,0xc7], sI .tzcnt [.r 8 64, .r 7 64]),
  ([0xf3,0x48,0x0f,0xbc,0x07], sI .tzcnt [.r 0 64, .mem {size := 8, base := some 7}]),
  ([0xf3,0x48,0x0f,0xbc,0x44,0x24,0x01], sI .tzcnt [.r 0 64, .mem {size := 8, base := some 4, disp := 1}]),
  ([0xf3,0x4f,0x0f,0xbc,0x7c,0xa5,0xf0], sI .tzcnt [.r 15 64, .mem {size := 8, base := some 13, index := some (12,4), disp := -16}]),
  ([0xf3,0x48,0x0f,0xbc,0x05,0xfc,0xff,0xff,0xff], sI .tzcnt [.r 0 64, .mem {size := 8, rel := true, disp := -4}])]

theorem decoded : ∀ p ∈ examples, decode p.1 = some (p.2, p.1.length) := by decide +kernel

def rejected : List Bytes := [
  [0xf3,0x48,0x0f], [0xf3,0x48,0x0f,0xbc], [0xf3,0x48,0x0f,0xbc,0x44],
  [0xf3,0x48,0x0f,0xbc,0x44,0x24], [0xf3,0x48,0x0f,0xbc,0x05,0x01,0x00,0x00],
  [0x48,0x0f,0xbc,0xc1], [0xf2,0x48,0x0f,0xbc,0xc1], [0xf3,0x0f,0xbc,0xc1],
  [0x66,0xf3,0x48,0x0f,0xbc,0xc1], [0xf0,0xf3,0x48,0x0f,0xbc,0xc1],
  [0x67,0xf3,0x48,0x0f,0xbc,0x07]]

theorem rejects : ∀ bs ∈ rejected, decode bs = none := by decide +kernel

theorem register_effect (d a : Fin 16) :
    sem (sI .tzcnt [.r d 64, .r a 64]) = some
      ({ sets := [(d, .op1 .tzcnt (.reg a)),
                  (Loc.cf, .op1 .eqz (.reg a)),
                  (Loc.zf, .op1 .eqz (.op1 .tzcnt (.reg a)))],
         undef := [.sf, .of] } : Micro) := by
  unfold sem
  change (ternary (.r d 64) (.r a 64) (.imm 0)
    (fun w a _ => let v := E.op1 .tzcnt (if w == 64 then a else .or a (.nat (2 ^ w)))
                 (v, [(.cf, .op1 .eqz a), (.zf, .op1 .eqz v)])) [.sf, .of]).map _ = _
  simp only [ternary, Operand.read, a.isLt, Option.bind_eq_bind, Option.bind_some]
  simp only [assign, oneMem, Operand.mem?, List.filter_cons, List.filter_nil,
    Option.isSome_none]
  simp only [setReg, Nat.not_le_of_lt d.isLt, loadOf]
  rfl

theorem memory_effect (d : Fin 16) (m : MemOp) (hm : m.size = 8) :
    sem (sI .tzcnt [.r d 64, .mem m]) = some
      ({ acc := some {addr := m.addr, size := 8, load := true},
         sets := [(d, .op1 .tzcnt (.m 0)),
                  (Loc.cf, .op1 .eqz (.m 0)),
                  (Loc.zf, .op1 .eqz (.op1 .tzcnt (.m 0)))],
         undef := [.sf, .of] } : Micro) := by
  unfold sem
  change (ternary (.r d 64) (.mem m) (.imm 0)
    (fun w a _ => let v := E.op1 .tzcnt (if w == 64 then a else .or a (.nat (2 ^ w)))
                 (v, [(.cf, .op1 .eqz a), (.zf, .op1 .eqz v)])) [.sf, .of]).map _ = _
  simp only [ternary, Operand.read, hm, Option.bind_eq_bind, Option.bind_some]
  simp only [assign, oneMem, Operand.mem?, List.filter_cons, List.filter_nil,
    Option.isSome_none, Option.isSome_some]
  simp only [setReg, Nat.not_le_of_lt d.isLt, loadOf, hm]
  rfl

#print axioms decoded
#print axioms rejects
#print axioms register_effect
#print axioms memory_effect
end ProcessorTzcnt
