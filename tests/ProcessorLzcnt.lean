-- SPDX-License-Identifier: Apache-2.0
import Isa.X86.Decode
import Isa.Sem
open Isa Isa.Core Isa.X86 Isa.X86.Dec
namespace ProcessorLzcnt
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def examples : List (Bytes × Instr) := [
  ([0xf3,0x44,0x0f,0xbd,0xc1], sI .lzcnt [.r 8 32, .r 1 32]),
  ([0xf3,0x48,0x0f,0xbd,0xfe], sI .lzcnt [.r 7 64, .r 6 64]),
  ([0xf3,0x0f,0xbd,0xc9], sI .lzcnt [.r 1 32, .r 1 32]),
  ([0xf3,0x48,0x0f,0xbd,0xc9], sI .lzcnt [.r 1 64, .r 1 64]),
  ([0xf3,0x45,0x0f,0xbd,0xf9], sI .lzcnt [.r 15 32, .r 9 32]),
  ([0xf3,0x4d,0x0f,0xbd,0xf9], sI .lzcnt [.r 15 64, .r 9 64]),
  ([0xf3,0x41,0x0f,0xbd,0xc0], sI .lzcnt [.r 0 32, .r 8 32]),
  ([0xf3,0x49,0x0f,0xbd,0xc0], sI .lzcnt [.r 0 64, .r 8 64]),
  ([0xf3,0x0f,0xbd,0x07], sI .lzcnt [.r 0 32, .mem {size := 4, base := some 7}]),
  ([0xf3,0x48,0x0f,0xbd,0x07], sI .lzcnt [.r 0 64, .mem {size := 8, base := some 7}]),
  ([0xf3,0x0f,0xbd,0x44,0x24,0x01], sI .lzcnt [.r 0 32, .mem {size := 4, base := some 4, disp := 1}]),
  ([0xf3,0x48,0x0f,0xbd,0x44,0x24,0x01], sI .lzcnt [.r 0 64, .mem {size := 8, base := some 4, disp := 1}]),
  ([0xf3,0x47,0x0f,0xbd,0x7c,0xa5,0xf0], sI .lzcnt [.r 15 32, .mem {size := 4, base := some 13, index := some (12,4), disp := -16}]),
  ([0xf3,0x4f,0x0f,0xbd,0x7c,0xa5,0xf0], sI .lzcnt [.r 15 64, .mem {size := 8, base := some 13, index := some (12,4), disp := -16}]),
  ([0xf3,0x0f,0xbd,0x05,0xfc,0xff,0xff,0xff], sI .lzcnt [.r 0 32, .mem {size := 4, rel := true, disp := -4}]),
  ([0xf3,0x48,0x0f,0xbd,0x05,0xfc,0xff,0xff,0xff], sI .lzcnt [.r 0 64, .mem {size := 8, rel := true, disp := -4}])]

theorem decoded : ∀ p ∈ examples, decode p.1 = some (p.2, p.1.length) := by decide +kernel

def rejected : List Bytes := [
  [0xf3,0x0f], [0xf3,0x0f,0xbd], [0xf3,0x48,0x0f,0xbd],
  [0xf3,0x0f,0xbd,0x44], [0xf3,0x48,0x0f,0xbd,0x44,0x24],
  [0xf3,0x0f,0xbd,0x05,0x01,0x00,0x00], [0xf3,0x48,0x0f,0xbd,0x05,0x01,0x00,0x00],
  [0x0f,0xbd,0xc1], [0x48,0x0f,0xbd,0xc1], [0xf2,0x0f,0xbd,0xc1],
  [0x66,0xf3,0x0f,0xbd,0xc1], [0x66,0xf3,0x48,0x0f,0xbd,0xc1],
  [0xf0,0xf3,0x0f,0xbd,0xc1], [0x67,0xf3,0x48,0x0f,0xbd,0x07]]

theorem rejects : ∀ bs ∈ rejected, decode bs = none := by decide +kernel

theorem register_effect (d a : Fin 16) (wide : Bool) :
    let bits := if wide then 64 else 32
    let src := if wide then E.reg a else (E.reg a).ext 0 32
    let count := if wide then E.op1 .lzcnt src else .sub (.op1 .lzcnt src) (.nat 32)
    sem (sI .lzcnt [.r d bits, .r a bits]) = some
      ({ sets := [(d, if wide then count else count.ext 0 32),
                  (Loc.cf, .op1 .eqz src), (Loc.zf, .op1 .eqz count)],
         undef := [.sf, .of] } : Micro) := by
  dsimp only
  unfold sem
  change (ternary (.r d (if wide then 64 else 32)) (.r a (if wide then 64 else 32)) (.imm 0)
    (fun w a _ => let v := if w == 64 then E.op1 .lzcnt a else .sub (.op1 .lzcnt a) (.nat (64-w))
                 (v, [(.cf, .op1 .eqz a), (.zf, .op1 .eqz v)])) [.sf, .of]).map _ = _
  cases wide
  all_goals
    simp only [ternary, Operand.read, a.isLt, Option.bind_eq_bind, Option.bind_some]
    simp only [assign, oneMem, Operand.mem?, List.filter_cons, List.filter_nil, Option.isSome_none]
    simp only [setReg, Nat.not_le_of_lt d.isLt, loadOf]
    rfl

theorem memory_effect (d : Fin 16) (m : MemOp) (wide : Bool)
    (hm : m.size = if wide then 8 else 4) :
    let bits := if wide then 64 else 32
    let count := if wide then E.op1 .lzcnt (.m 0) else .sub (.op1 .lzcnt (.m 0)) (.nat 32)
    sem (sI .lzcnt [.r d bits, .mem m]) = some
      ({ acc := some {addr := m.addr, size := if wide then 8 else 4, load := true},
         sets := [(d, if wide then count else count.ext 0 32),
                  (Loc.cf, .op1 .eqz (.m 0)), (Loc.zf, .op1 .eqz count)],
         undef := [.sf, .of] } : Micro) := by
  dsimp only
  unfold sem
  change (ternary (.r d (if wide then 64 else 32)) (.mem m) (.imm 0)
    (fun w a _ => let v := if w == 64 then E.op1 .lzcnt a else .sub (.op1 .lzcnt a) (.nat (64-w))
                 (v, [(.cf, .op1 .eqz a), (.zf, .op1 .eqz v)])) [.sf, .of]).map _ = _
  cases wide
  all_goals
    simp only [ternary, Operand.read, hm, Option.bind_eq_bind, Option.bind_some]
    simp only [assign, oneMem, Operand.mem?, List.filter_cons, List.filter_nil,
      Option.isSome_none, Option.isSome_some]
    simp only [setReg, Nat.not_le_of_lt d.isLt, loadOf, hm]
    rfl
#print axioms decoded
#print axioms rejects
#print axioms register_effect
#print axioms memory_effect
end ProcessorLzcnt
