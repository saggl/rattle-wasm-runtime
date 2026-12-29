-- SPDX-License-Identifier: Apache-2.0
-- Memory readback at the two proved call boundaries, including modular addresses.
import ProcessorCall
open Isa Isa.Core ProcessorCall
attribute [local irreducible] Mem.word Mem.write entryState resumeState BitVec.add BitVec.sub

example : ∀ (base : W) (s : State),
    let out := entryState base s
    out.mem.word (out.reg 4) 8 0 = base+74 ∧
    out.mem.word (out.reg 4+8) 8 0 = s.reg 3 ∧
    out.mem.word (out.reg 4+16) 8 0 = s.reg 4+296 ∧
    out.mem.word (s.reg 4+296) 8 0 = s.mem.word (s.reg 4+56) 8 0 ∧
    out.mem.word (s.reg 4+304) 8 0 = s.mem.word (s.reg 4+64) 8 0 ∧
    out.mem.word (s.reg 4+312) 8 0 = s.mem.word (s.reg 4+72) 8 0 :=
  @ProcessorCall.entry_stack

example : ∀ (base : W) (s : State),
    let out := resumeState base s
    out.mem.word (s.reg 4+120) 8 0 = s.reg 2 ∧
    out.mem.word (s.reg 4+128) 8 0 = s.reg 6 ∧
    out.mem.word (s.reg 4+56) 8 0 = s.reg 7 ∧
    out.mem.word (s.reg 4+64) 8 0 = s.reg 8 ∧
    out.mem.word (s.reg 4+72) 8 0 = s.reg 9 :=
  @ProcessorCall.resume_stack
