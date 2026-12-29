-- SPDX-License-Identifier: Apache-2.0
import Isa.Sym.Sound
import Isa.LinkSound
import Isa.AbiLemmas

namespace ProcessorDivision64
open Isa Isa.Core Isa.X86 Isa.Sym
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
-- INPUTS

def scan : Nat → Nat → List Byte → List (Nat × Nat × Instr)
  | 0, _, _ => []
  | n+1, off, bytes => match X86.decode bytes with
    | none => []
    | some (ins,len) => (off,len,ins)::scan n (off+len) (bytes.drop len)
def rows := scan bs.length 0 bs
def offsets := rows.map (·.1)
def instr (r : Nat × Nat × Instr) : Instr :=
  {r.2.2 with ops := r.2.2.ops.map fun o => match o with
    | .rel d => .label (.code (offsets.idxOf (BitVec.ofNat 64 (r.1+r.2.1)+d).toNat))
    | o => o}
def prog : Program := ⟨rows.map instr,[],[]⟩
def img : Image := ⟨false,bs,offsets++[bs.length],[]⟩

theorem linked (base : W) : Link.Linked prog img Observer.standard base :=
  Link.Linked.ofParts 85 1 (by decide +kernel) (by decide +kernel) nofun
    fun j hj => by
      have : j = 0 := by omega
      subst j
      decide +kernel

def job : Job := {
  entry := 0, regions := [⟨0,0,8,false⟩], aligns := [],
  pre := [(.reg 4,.ptr 0 0),(.cell 0 0,.inp 3),(.reg 6,.inp 0),(.reg 2,.inp 1),(.reg 7,.inp 2)],
  nArg := 3, pub := [0,1,2],
    outs := [.reg 0,.reg 2], steps := 9, uses := [], path := [true] }

def calls : Calls := ⟨fun _ _ => [], fun _ _ => True⟩

-- All paths share the entry, input registers and read-only return slot.
def pathContract (post : List (Place × Val)) : Contract :=
  {entry := 0, regions := job.regions, aligns := [], pre := job.pre,
   post, exit := .inp 3, pub := [0,1,2]}

-- Literal certificates are rechecked against the decoded bytes.

def zeroJob : Job := {job with steps := 5, path := [false]}
def zeroCert : Contract × Fn :=
  (pathContract [(.reg 0, .out 0), (.reg 2, .out 1), (.reg 1, .inp 1), (.reg 4, .ptr 0 0x0000000000000008#64), (.reg 6, .inp 0), (.reg 7, .inp 2), (.reg 16, .c 0x0000000000000000#64), (.reg 17, .c 0x0000000000000001#64), (.reg 18, .c 0x0000000000000000#64), (.reg 19, .c 0x0000000000000000#64)],
   {nIn := 3, body :=
     [.op (.eqz) (.n 1) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 3) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 4) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 5)],
    outs := [.c 0x0000000000000000#64, .n 1] })

def remLowJob : Job := {job with steps := 36, path := [true, true, true, true, true, true, true]}
def remLowCert : Contract × Fn :=
  (pathContract [(.reg 0, .out 0), (.reg 2, .out 1), (.reg 1, .any), (.reg 4, .ptr 0 0x0000000000000008#64), (.reg 6, .inp 0), (.reg 7, .inp 2), (.reg 8, .any), (.reg 9, .any), (.reg 11, .c 0x8000000000000000#64), (.reg 16, .any), (.reg 17, .any), (.reg 18, .any), (.reg 19, .any)],
   {nIn := 3, body :=
     [.op (.eqz) (.n 1) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 3) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 4),
      .cat [{ src := .n 2, lo := 0, len := 8 }],
      .op (.sub) (.n 5) (.c 0x000000000000006e#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 6, lo := 0, len := 8 }],
      .op (.eqz) (.n 7) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 8) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 9),
      .op (.sub) (.n 5) (.c 0x0000000000000070#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 10, lo := 0, len := 8 }],
      .op (.eqz) (.n 11) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 12) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 13),
      .op (.sub) (.n 5) (.c 0x000000000000006d#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 14, lo := 0, len := 8 }],
      .op (.eqz) (.n 15) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 16) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 17),
      .op (.sub) (.c 0x0000000000000000#64) (.n 0) (.c 0x0000000000000000#64),
      .op (.sub) (.n 0) (.c 0x8000000000000000#64) (.c 0x0000000000000000#64),
      .op (.borrow 64) (.n 0) (.c 0x8000000000000000#64) (.c 0x0000000000000000#64),
      .op (.mux) (.n 20) (.n 0) (.n 18),
      .op (.sub) (.c 0x0000000000000000#64) (.n 1) (.c 0x0000000000000000#64),
      .op (.sub) (.n 1) (.c 0x8000000000000000#64) (.c 0x0000000000000000#64),
      .op (.borrow 64) (.n 1) (.c 0x8000000000000000#64) (.c 0x0000000000000000#64),
      .op (.mux) (.n 24) (.n 1) (.n 22),
      .op (.eqz) (.n 25) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 26) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 27),
      .assert (.n 17),
      .op (.div2) (.c 0x0000000000000000#64) (.n 21) (.n 25),
      .op (.rem2) (.c 0x0000000000000000#64) (.n 21) (.n 25),
      .op (.ltu) (.c 0x0000000000000000#64) (.n 25) (.c 0x0000000000000000#64),
      .assert (.n 30),
      .assert (.n 20)],
    outs := [.c 0x0000000000000001#64, .n 29] })

def remHighJob : Job := {job with steps := 38, path := [true, true, true, true, true, true, false]}
def remHighCert : Contract × Fn :=
  (pathContract [(.reg 0, .out 0), (.reg 2, .out 1), (.reg 1, .any), (.reg 4, .ptr 0 0x0000000000000008#64), (.reg 6, .inp 0), (.reg 7, .inp 2), (.reg 8, .any), (.reg 9, .any), (.reg 11, .c 0x8000000000000000#64), (.reg 16, .any), (.reg 17, .any), (.reg 18, .any), (.reg 19, .any)],
   {nIn := 3, body :=
     [.op (.eqz) (.n 1) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 3) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 4),
      .cat [{ src := .n 2, lo := 0, len := 8 }],
      .op (.sub) (.n 5) (.c 0x000000000000006e#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 6, lo := 0, len := 8 }],
      .op (.eqz) (.n 7) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 8) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 9),
      .op (.sub) (.n 5) (.c 0x0000000000000070#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 10, lo := 0, len := 8 }],
      .op (.eqz) (.n 11) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 12) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 13),
      .op (.sub) (.n 5) (.c 0x000000000000006d#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 14, lo := 0, len := 8 }],
      .op (.eqz) (.n 15) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 16) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 17),
      .op (.sub) (.c 0x0000000000000000#64) (.n 0) (.c 0x0000000000000000#64),
      .op (.sub) (.n 0) (.c 0x8000000000000000#64) (.c 0x0000000000000000#64),
      .op (.borrow 64) (.n 0) (.c 0x8000000000000000#64) (.c 0x0000000000000000#64),
      .op (.mux) (.n 20) (.n 0) (.n 18),
      .op (.sub) (.c 0x0000000000000000#64) (.n 1) (.c 0x0000000000000000#64),
      .op (.sub) (.n 1) (.c 0x8000000000000000#64) (.c 0x0000000000000000#64),
      .op (.borrow 64) (.n 1) (.c 0x8000000000000000#64) (.c 0x0000000000000000#64),
      .op (.mux) (.n 24) (.n 1) (.n 22),
      .op (.eqz) (.n 25) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 26) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 27),
      .assert (.n 17),
      .op (.div2) (.c 0x0000000000000000#64) (.n 21) (.n 25),
      .op (.rem2) (.c 0x0000000000000000#64) (.n 21) (.n 25),
      .op (.ltu) (.c 0x0000000000000000#64) (.n 25) (.c 0x0000000000000000#64),
      .assert (.n 30),
      .op (.eqz) (.n 20) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 31),
      .op (.sub) (.c 0x0000000000000000#64) (.n 29) (.c 0x0000000000000000#64)],
    outs := [.c 0x0000000000000001#64, .n 32] })

def quotSameJob : Job := {job with steps := 47, path := [true, true, true, false, true, true, false, true]}
def quotSameCert : Contract × Fn :=
  (pathContract [(.reg 0, .out 0), (.reg 2, .out 1), (.reg 1, .any), (.reg 4, .ptr 0 0x0000000000000008#64), (.reg 6, .inp 0), (.reg 7, .any), (.reg 8, .any), (.reg 9, .any), (.reg 11, .c 0x8000000000000000#64), (.reg 16, .any), (.reg 17, .any), (.reg 18, .any), (.reg 19, .any)],
   {nIn := 3, body :=
     [.op (.eqz) (.n 1) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 3) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 4),
      .cat [{ src := .n 2, lo := 0, len := 8 }],
      .op (.sub) (.n 5) (.c 0x000000000000006e#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 6, lo := 0, len := 8 }],
      .op (.eqz) (.n 7) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 8) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 9),
      .op (.sub) (.n 5) (.c 0x0000000000000070#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 10, lo := 0, len := 8 }],
      .op (.eqz) (.n 11) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 12) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 13),
      .op (.sub) (.n 5) (.c 0x000000000000006d#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 14, lo := 0, len := 8 }],
      .op (.eqz) (.n 15) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 16) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 17) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 18),
      .op (.sub) (.n 0) (.c 0x8000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 19) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 20) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 21),
      .op (.sub) (.c 0x0000000000000000#64) (.n 0) (.c 0x0000000000000000#64),
      .op (.borrow 64) (.n 0) (.c 0x8000000000000000#64) (.c 0x0000000000000000#64),
      .op (.mux) (.n 23) (.n 0) (.n 22),
      .op (.sub) (.c 0x0000000000000000#64) (.n 1) (.c 0x0000000000000000#64),
      .op (.sub) (.n 1) (.c 0x8000000000000000#64) (.c 0x0000000000000000#64),
      .op (.borrow 64) (.n 1) (.c 0x8000000000000000#64) (.c 0x0000000000000000#64),
      .op (.mux) (.n 27) (.n 1) (.n 25),
      .op (.eqz) (.n 28) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 29) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 30),
      .op (.eqz) (.n 17) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 31),
      .op (.div2) (.c 0x0000000000000000#64) (.n 24) (.n 28),
      .op (.rem2) (.c 0x0000000000000000#64) (.n 24) (.n 28),
      .op (.ltu) (.c 0x0000000000000000#64) (.n 28) (.c 0x0000000000000000#64),
      .assert (.n 34),
      .op (.eqz) (.n 23) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 27) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.sub) (.n 35) (.n 36) (.c 0x0000000000000000#64),
      .cat [{ src := .n 37, lo := 0, len := 32 }],
      .op (.eqz) (.n 38) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 39)],
    outs := [.c 0x0000000000000001#64, .n 32] })

def quotOppositeJob : Job := {job with steps := 49, path := [true, true, true, false, true, true, false, false]}
def quotOppositeCert : Contract × Fn :=
  (pathContract [(.reg 0, .out 0), (.reg 2, .out 1), (.reg 1, .any), (.reg 4, .ptr 0 0x0000000000000008#64), (.reg 6, .inp 0), (.reg 7, .any), (.reg 8, .any), (.reg 9, .any), (.reg 11, .c 0x8000000000000000#64), (.reg 16, .any), (.reg 17, .any), (.reg 18, .any), (.reg 19, .any)],
   {nIn := 3, body :=
     [.op (.eqz) (.n 1) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 3) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 4),
      .cat [{ src := .n 2, lo := 0, len := 8 }],
      .op (.sub) (.n 5) (.c 0x000000000000006e#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 6, lo := 0, len := 8 }],
      .op (.eqz) (.n 7) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 8) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 9),
      .op (.sub) (.n 5) (.c 0x0000000000000070#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 10, lo := 0, len := 8 }],
      .op (.eqz) (.n 11) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 12) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 13),
      .op (.sub) (.n 5) (.c 0x000000000000006d#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 14, lo := 0, len := 8 }],
      .op (.eqz) (.n 15) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 16) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 17) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 18),
      .op (.sub) (.n 0) (.c 0x8000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 19) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 20) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 21),
      .op (.sub) (.c 0x0000000000000000#64) (.n 0) (.c 0x0000000000000000#64),
      .op (.borrow 64) (.n 0) (.c 0x8000000000000000#64) (.c 0x0000000000000000#64),
      .op (.mux) (.n 23) (.n 0) (.n 22),
      .op (.sub) (.c 0x0000000000000000#64) (.n 1) (.c 0x0000000000000000#64),
      .op (.sub) (.n 1) (.c 0x8000000000000000#64) (.c 0x0000000000000000#64),
      .op (.borrow 64) (.n 1) (.c 0x8000000000000000#64) (.c 0x0000000000000000#64),
      .op (.mux) (.n 27) (.n 1) (.n 25),
      .op (.eqz) (.n 28) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 29) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 30),
      .op (.eqz) (.n 17) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 31),
      .op (.div2) (.c 0x0000000000000000#64) (.n 24) (.n 28),
      .op (.rem2) (.c 0x0000000000000000#64) (.n 24) (.n 28),
      .op (.ltu) (.c 0x0000000000000000#64) (.n 28) (.c 0x0000000000000000#64),
      .assert (.n 34),
      .op (.eqz) (.n 23) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 27) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.sub) (.n 35) (.n 36) (.c 0x0000000000000000#64),
      .cat [{ src := .n 37, lo := 0, len := 32 }],
      .op (.eqz) (.n 38) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 39) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 40),
      .op (.sub) (.c 0x0000000000000000#64) (.n 32) (.c 0x0000000000000000#64)],
    outs := [.c 0x0000000000000001#64, .n 41] })

def minOppositeJob : Job := {job with steps := 51, path := [true, true, true, false, false, true, true, false, false]}
def minOppositeCert : Contract × Fn :=
  (pathContract [(.reg 0, .out 0), (.reg 2, .out 1), (.reg 1, .any), (.reg 4, .ptr 0 0x0000000000000008#64), (.reg 6, .inp 0), (.reg 7, .any), (.reg 8, .any), (.reg 9, .any), (.reg 11, .c 0x8000000000000000#64), (.reg 16, .any), (.reg 17, .any), (.reg 18, .any), (.reg 19, .any)],
   {nIn := 3, body :=
     [.op (.eqz) (.n 1) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 3) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 4),
      .cat [{ src := .n 2, lo := 0, len := 8 }],
      .op (.sub) (.n 5) (.c 0x000000000000006e#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 6, lo := 0, len := 8 }],
      .op (.eqz) (.n 7) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 8) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 9),
      .op (.sub) (.n 5) (.c 0x0000000000000070#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 10, lo := 0, len := 8 }],
      .op (.eqz) (.n 11) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 12) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 13),
      .op (.sub) (.n 5) (.c 0x000000000000006d#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 14, lo := 0, len := 8 }],
      .op (.eqz) (.n 15) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 16) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 17) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 18),
      .op (.sub) (.n 0) (.c 0x8000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 19) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 20) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 21) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 22),
      .op (.sub) (.n 1) (.c 0xffffffffffffffff#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 23) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 24) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 25),
      .op (.sub) (.c 0x0000000000000000#64) (.n 0) (.c 0x0000000000000000#64),
      .op (.borrow 64) (.n 0) (.c 0x8000000000000000#64) (.c 0x0000000000000000#64),
      .op (.mux) (.n 27) (.n 0) (.n 26),
      .op (.sub) (.c 0x0000000000000000#64) (.n 1) (.c 0x0000000000000000#64),
      .op (.sub) (.n 1) (.c 0x8000000000000000#64) (.c 0x0000000000000000#64),
      .op (.borrow 64) (.n 1) (.c 0x8000000000000000#64) (.c 0x0000000000000000#64),
      .op (.mux) (.n 31) (.n 1) (.n 29),
      .op (.eqz) (.n 32) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 33) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 34),
      .op (.eqz) (.n 17) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 35),
      .op (.div2) (.c 0x0000000000000000#64) (.n 28) (.n 32),
      .op (.rem2) (.c 0x0000000000000000#64) (.n 28) (.n 32),
      .op (.ltu) (.c 0x0000000000000000#64) (.n 32) (.c 0x0000000000000000#64),
      .assert (.n 38),
      .op (.eqz) (.n 27) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 31) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.sub) (.n 39) (.n 40) (.c 0x0000000000000000#64),
      .cat [{ src := .n 41, lo := 0, len := 32 }],
      .op (.eqz) (.n 42) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 43) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 44),
      .op (.sub) (.c 0x0000000000000000#64) (.n 36) (.c 0x0000000000000000#64)],
    outs := [.c 0x0000000000000001#64, .n 45] })

def minSameJob : Job := {job with steps := 49, path := [true, true, true, false, false, true, true, false, true]}
def minSameCert : Contract × Fn :=
  (pathContract [(.reg 0, .out 0), (.reg 2, .out 1), (.reg 1, .any), (.reg 4, .ptr 0 0x0000000000000008#64), (.reg 6, .inp 0), (.reg 7, .any), (.reg 8, .any), (.reg 9, .any), (.reg 11, .c 0x8000000000000000#64), (.reg 16, .any), (.reg 17, .any), (.reg 18, .any), (.reg 19, .any)],
   {nIn := 3, body :=
     [.op (.eqz) (.n 1) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 3) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 4),
      .cat [{ src := .n 2, lo := 0, len := 8 }],
      .op (.sub) (.n 5) (.c 0x000000000000006e#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 6, lo := 0, len := 8 }],
      .op (.eqz) (.n 7) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 8) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 9),
      .op (.sub) (.n 5) (.c 0x0000000000000070#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 10, lo := 0, len := 8 }],
      .op (.eqz) (.n 11) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 12) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 13),
      .op (.sub) (.n 5) (.c 0x000000000000006d#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 14, lo := 0, len := 8 }],
      .op (.eqz) (.n 15) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 16) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 17) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 18),
      .op (.sub) (.n 0) (.c 0x8000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 19) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 20) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 21) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 22),
      .op (.sub) (.n 1) (.c 0xffffffffffffffff#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 23) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 24) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 25),
      .op (.sub) (.c 0x0000000000000000#64) (.n 0) (.c 0x0000000000000000#64),
      .op (.borrow 64) (.n 0) (.c 0x8000000000000000#64) (.c 0x0000000000000000#64),
      .op (.mux) (.n 27) (.n 0) (.n 26),
      .op (.sub) (.c 0x0000000000000000#64) (.n 1) (.c 0x0000000000000000#64),
      .op (.sub) (.n 1) (.c 0x8000000000000000#64) (.c 0x0000000000000000#64),
      .op (.borrow 64) (.n 1) (.c 0x8000000000000000#64) (.c 0x0000000000000000#64),
      .op (.mux) (.n 31) (.n 1) (.n 29),
      .op (.eqz) (.n 32) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 33) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 34),
      .op (.eqz) (.n 17) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 35),
      .op (.div2) (.c 0x0000000000000000#64) (.n 28) (.n 32),
      .op (.rem2) (.c 0x0000000000000000#64) (.n 28) (.n 32),
      .op (.ltu) (.c 0x0000000000000000#64) (.n 32) (.c 0x0000000000000000#64),
      .assert (.n 38),
      .op (.eqz) (.n 27) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 31) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.sub) (.n 39) (.n 40) (.c 0x0000000000000000#64),
      .cat [{ src := .n 41, lo := 0, len := 32 }],
      .op (.eqz) (.n 42) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 43)],
    outs := [.c 0x0000000000000001#64, .n 36] })

def overflowJob : Job := {job with steps := 16, path := [true, true, true, false, false, false]}
def overflowCert : Contract × Fn :=
  (pathContract [(.reg 0, .out 0), (.reg 2, .out 1), (.reg 1, .inp 1), (.reg 4, .ptr 0 0x0000000000000008#64), (.reg 6, .inp 0), (.reg 7, .inp 2), (.reg 11, .c 0x8000000000000000#64), (.reg 16, .c 0x0000000000000000#64), (.reg 17, .c 0x0000000000000001#64), (.reg 18, .c 0x0000000000000000#64), (.reg 19, .c 0x0000000000000000#64)],
   {nIn := 3, body :=
     [.op (.eqz) (.n 1) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 3) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 4),
      .cat [{ src := .n 2, lo := 0, len := 8 }],
      .op (.sub) (.n 5) (.c 0x000000000000006e#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 6, lo := 0, len := 8 }],
      .op (.eqz) (.n 7) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 8) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 9),
      .op (.sub) (.n 5) (.c 0x0000000000000070#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 10, lo := 0, len := 8 }],
      .op (.eqz) (.n 11) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 12) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 13),
      .op (.sub) (.n 5) (.c 0x000000000000006d#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 14, lo := 0, len := 8 }],
      .op (.eqz) (.n 15) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 16) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 17) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 18),
      .op (.sub) (.n 0) (.c 0x8000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 19) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 20) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 21) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 22),
      .op (.sub) (.n 1) (.c 0xffffffffffffffff#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 23) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 24) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 25) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 26)],
    outs := [.c 0x0000000000000000#64, .n 1] })

def unsignedQuotJob : Job := {job with steps := 12, path := [true, false]}
def unsignedQuotCert : Contract × Fn :=
  (pathContract [(.reg 0, .out 0), (.reg 2, .out 1), (.reg 1, .inp 1), (.reg 4, .ptr 0 0x0000000000000008#64), (.reg 6, .inp 0), (.reg 7, .inp 2), (.reg 11, .inp 1), (.reg 16, .any), (.reg 17, .any), (.reg 18, .any), (.reg 19, .any)],
   {nIn := 3, body :=
     [.op (.eqz) (.n 1) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 3) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 4),
      .cat [{ src := .n 2, lo := 0, len := 8 }],
      .op (.sub) (.n 5) (.c 0x000000000000006e#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 6, lo := 0, len := 8 }],
      .op (.eqz) (.n 7) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 8) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 9) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 10),
      .op (.div2) (.c 0x0000000000000000#64) (.n 0) (.n 1),
      .op (.rem2) (.c 0x0000000000000000#64) (.n 0) (.n 1),
      .op (.ltu) (.c 0x0000000000000000#64) (.n 1) (.c 0x0000000000000000#64),
      .assert (.n 13)],
    outs := [.c 0x0000000000000001#64, .n 11] })

def unsignedRemJob : Job := {job with steps := 13, path := [true, true, false]}
def unsignedRemCert : Contract × Fn :=
  (pathContract [(.reg 0, .out 0), (.reg 2, .out 1), (.reg 1, .inp 1), (.reg 4, .ptr 0 0x0000000000000008#64), (.reg 6, .inp 0), (.reg 7, .inp 2), (.reg 11, .inp 1), (.reg 16, .any), (.reg 17, .any), (.reg 18, .any), (.reg 19, .any)],
   {nIn := 3, body :=
     [.op (.eqz) (.n 1) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 3) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 4),
      .cat [{ src := .n 2, lo := 0, len := 8 }],
      .op (.sub) (.n 5) (.c 0x000000000000006e#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 6, lo := 0, len := 8 }],
      .op (.eqz) (.n 7) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 8) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 9),
      .op (.sub) (.n 5) (.c 0x0000000000000070#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 10, lo := 0, len := 8 }],
      .op (.eqz) (.n 11) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 12) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 13) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 14),
      .op (.div2) (.c 0x0000000000000000#64) (.n 0) (.n 1),
      .op (.rem2) (.c 0x0000000000000000#64) (.n 0) (.n 1),
      .op (.ltu) (.c 0x0000000000000000#64) (.n 1) (.c 0x0000000000000000#64),
      .assert (.n 17)],
    outs := [.c 0x0000000000000001#64, .n 16] })

def cert (i : Fin 10) : Contract × Fn :=
  [zeroCert,remLowCert,remHighCert,quotSameCert,quotOppositeCert,minOppositeCert,minSameCert,overflowCert,unsignedQuotCert,unsignedRemCert].getD i.val zeroCert
def pathJob (i : Fin 10) : Job :=
  [zeroJob,remLowJob,remHighJob,quotSameJob,quotOppositeJob,minOppositeJob,minSameJob,overflowJob,unsignedQuotJob,unsignedRemJob].getD i.val zeroJob
theorem checked_paths : ∀ i, check prog (pathJob i) = some (cert i) := by decide +kernel
theorem valid_path (i : Fin 10) : img.Valid (fun x => x.toNat % 1 = 0)
    Observer.standard (cert i).1 ((cert i).2.eval calls) ((cert i).2.Pre calls) := by
  apply Link.valid (p := prog) (o := Observer.standard)
    (by decide +kernel) (by simp) (by decide +kernel)
    (Link.fits_ok (I := img) (al := 1) (by decide +kernel))
    (fun base _ => linked base)
  intro env loaded
  exact check_sound loaded (checked_paths i) (by
    have noUses : ∀ i, (pathJob i).uses = [] := by decide +kernel
    simp [noUses])

def clobbers : List Loc := [0,1,2,4,7,8,9,11,16,17,18,19]

def shape (c : Contract) : Prop :=
  c.entry = 0 ∧ c.regions = job.regions ∧ c.aligns = [] ∧ c.pre = job.pre ∧
  c.exit = .inp 3 ∧
  [(.reg 0,.out 0),(.reg 2,.out 1),(.reg 4,.ptr 0 8),(.reg 6,.inp 0)].all (c.post.contains ·) = true ∧
  c.post.all (fun e => match e.1 with
    | .reg l => clobbers.contains l || decide (e = (.reg 6,.inp 0))
    | _ => false) = true
instance (c : Contract) : Decidable (shape c) := by unfold shape; infer_instance

theorem shapes : ∀ i, shape (cert i).1 := by decide +kernel

theorem execute_path (i : Fin 10) (base : W) (s : State) (u : Nat → Loc → W)
    (loaded : img.In base s.mem) (pc : s.rip = base)
    (codeRoom : base.toNat + bs.length ≤ 2^64)
    (stackRoom : (s.reg 4).toNat + 8 ≤ 2^64)
    (condition : (cert i).2.Pre calls [s.reg 6,s.reg 2,s.reg 7,s.mem.word (s.reg 4) 8 0]) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      out.reg 0 = ((cert i).2.eval calls [s.reg 6,s.reg 2,s.reg 7,s.mem.word (s.reg 4) 8 0]).getD 0 0 ∧
      out.reg 2 = ((cert i).2.eval calls [s.reg 6,s.reg 2,s.reg 7,s.mem.word (s.reg 4) 8 0]).getD 1 0 ∧
      out.rip = s.mem.word (s.reg 4) 8 0 ∧ out.reg 4 = s.reg 4+8 ∧
      out.mem = s.mem ∧
      (∀ l, l ∉ clobbers → out.reg l = s.reg l) ∧
      (∀ e ∈ es, e.size = 0 ∨
        (e.isStore = false ∧ (s.reg 4).toNat ≤ e.addr.toNat ∧ e.addr.toNat+e.size ≤ (s.reg 4).toNat+8)) ∧
      (∀ e ∈ es, img.Runs base e) := by
  obtain ⟨entry,regions,aligns,inputs,exit,places,touched⟩ := shapes i
  have place p (hp : p ∈ [(.reg 0,.out 0),(.reg 2,.out 1),(.reg 4,.ptr 0 8),(.reg 6,.inp 0)]) :
      p ∈ (cert i).1.post := List.contains_iff_mem.mp (List.all_eq_true.mp places p hp)
  let β : Nat → W := fun _ => s.reg 4
  let xs := [s.reg 6,s.reg 2,s.reg 7,s.mem.word (s.reg 4) 8 0]
  have all : (cert i).1.all img.program = [⟨0,0,8,false⟩] := by
    change [] ++ (cert i).1.regions = _
    rw [regions]
    rfl
  have layout : Layout (img.symbols base) img.program (cert i).1 β := by
    constructor
    · intro j d h; cases h
    · intro r hr
      rw [all] at hr
      have : r = ⟨0,0,8,false⟩ := by simpa using hr
      subst r
      exact stackRoom
    · rw [aligns]; simp
    · intro r hr r' hr' writable
      rw [all] at hr
      have : r = ⟨0,0,8,false⟩ := by simpa using hr
      subst r
      cases writable
  have pre : (cert i).1.Pre (img.symbols base) img.program β xs s := by
    constructor
    · rw [entry]
      change s.rip = base + 0
      simpa using pc
    · intro j d h; cases h
    · intro p hp
      rw [inputs] at hp
      change p ∈ [(.reg 4,.ptr 0 0),(.cell 0 0,.inp 3),(.reg 6,.inp 0),(.reg 2,.inp 1),(.reg 7,.inp 2)] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · change s.reg 4 = s.reg 4 + 0; simp
      · refine ⟨s.mem.word (s.reg 4) 8 0, rfl, ?_⟩
        intro r hr j hj inside
        simpa [addr,β] using Abi.word_byte s.mem (s.reg 4) 8 0 j hj (by simpa using hj)
      · rfl
      · rfl
      · rfl
  obtain ⟨trace,pad,_,run⟩ := (valid_path i).2 base ⟨codeRoom, Nat.mod_one _⟩
  obtain ⟨n,out,es,ran,_,post,safe⟩ := run β xs s u layout pre condition loaded (by
    intro r hr writable
    rw [regions] at hr
    have : r = ⟨0,0,8,false⟩ := by simpa [job] using hr
    subst r
    cases writable)
  refine ⟨n,out,es,ran,?_,?_,?_,?_,?_,?_,?_,fun e he => (safe e he).2⟩
  · exact post.places (.reg 0,.out 0) (place (.reg 0,.out 0) (by decide))
  · exact post.places (.reg 2,.out 1) (place (.reg 2,.out 1) (by decide))
  · have := post.rip
    rw [exit] at this
    exact this
  · exact post.places (.reg 4,.ptr 0 8) (place (.reg 4,.ptr 0 8) (by decide))
  · funext a
    rcases post.mem a with h | ⟨r,hr,w,_⟩
    · exact h
    · rw [regions] at hr
      have : r = ⟨0,0,8,false⟩ := by simpa [job] using hr
      subst r
      cases w
  · intro l hl
    by_cases h : l = 6
    · subst l
      exact post.places (.reg 6,.inp 0) (place (.reg 6,.inp 0) (by decide))
    apply post.regs
    intro v hv
    have t := List.all_eq_true.mp touched (.reg l,v) hv
    simp [hl,h] at t
  · intro e he
    by_cases zero : e.size = 0
    · exact Or.inl zero
    have t := (safe e he).1
    rw [Event.Safe, all] at t
    rcases t with h | ⟨r,hr,o,lo,hi,ad,st⟩
    · exact Or.inl h
    have : r = ⟨0,0,8,false⟩ := by simpa using hr
    subst r
    refine Or.inr ⟨?_,?_,?_⟩
    · cases h : e.isStore
      · rfl
      · exact False.elim (Bool.noConfusion (st h))
    all_goals
      simp only [addr,β] at ad
      rw [ad,BitVec.toNat_add,BitVec.toNat_ofNat]
      dsimp only at lo hi
      have := (s.reg 4).isLt
      omega


end ProcessorDivision64
