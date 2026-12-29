-- SPDX-License-Identifier: Apache-2.0
import Isa.Sym.Sound
import Isa.LinkSound
import Isa.AbiLemmas

namespace ProcessorDivision32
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
  Link.Linked.ofParts 80 1 (by decide +kernel) (by decide +kernel) nofun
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

-- Literal results of Sym.check. checked_paths rechecks every certificate in
-- the kernel against the program decoded from the current runtime bytes.


def zeroJob : Job := {job with steps := 6, path := [false]}
def zeroCert : Contract × Fn :=
  (pathContract [(.reg 0, .out 0), (.reg 2, .out 1), (.reg 1, .any), (.reg 4, .ptr 0 0x0000000000000008#64), (.reg 6, .any), (.reg 7, .inp 2), (.reg 16, .c 0x0000000000000000#64), (.reg 17, .c 0x0000000000000001#64), (.reg 18, .c 0x0000000000000000#64), (.reg 19, .c 0x0000000000000000#64)],
   {nIn := 3, body :=
     [.cat [{ src := .n 1, lo := 0, len := 32 }],
      .op (.eqz) (.n 3) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 4) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 5) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 6)],
    outs := [.c 0x0000000000000000#64, .n 1] })

def remLowJob : Job := {job with steps := 34, path := [true, true, true, true, true, true, true]}
def remLowCert : Contract × Fn :=
  (pathContract [(.reg 0, .out 0), (.reg 2, .out 1), (.reg 1, .any), (.reg 4, .ptr 0 0x0000000000000008#64), (.reg 6, .any), (.reg 7, .inp 2), (.reg 8, .any), (.reg 9, .any), (.reg 11, .any), (.reg 16, .any), (.reg 17, .any), (.reg 18, .any), (.reg 19, .any)],
   {nIn := 3, body :=
     [.cat [{ src := .n 1, lo := 0, len := 32 }],
      .op (.eqz) (.n 3) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 4) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 5),
      .cat [{ src := .n 2, lo := 0, len := 8 }],
      .op (.sub) (.n 6) (.c 0x000000000000006e#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 7, lo := 0, len := 8 }],
      .op (.eqz) (.n 8) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 9) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 10),
      .op (.sub) (.n 6) (.c 0x0000000000000070#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 11, lo := 0, len := 8 }],
      .op (.eqz) (.n 12) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 13) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 14),
      .op (.sub) (.n 6) (.c 0x000000000000006d#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 15, lo := 0, len := 8 }],
      .op (.eqz) (.n 16) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 17) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 18),
      .cat [{ src := .n 0, lo := 0, len := 32 }],
      .op (.sub) (.c 0x0000000000000000#64) (.n 19) (.c 0x0000000000000000#64),
      .op (.sub) (.n 19) (.c 0x0000000080000000#64) (.c 0x0000000000000000#64),
      .op (.borrow 32) (.n 0) (.c 0x0000000080000000#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 20, lo := 0, len := 32 }],
      .op (.mux) (.n 22) (.n 19) (.n 23),
      .op (.sub) (.c 0x0000000000000000#64) (.n 3) (.c 0x0000000000000000#64),
      .op (.sub) (.n 3) (.c 0x0000000080000000#64) (.c 0x0000000000000000#64),
      .op (.borrow 32) (.n 1) (.c 0x0000000080000000#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 25, lo := 0, len := 32 }],
      .op (.mux) (.n 27) (.n 3) (.n 28),
      .cat [{ src := .n 29, lo := 0, len := 32 }],
      .op (.eqz) (.n 30) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 31) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 32),
      .assert (.n 18),
      .cat [{ src := .n 24, lo := 0, len := 32 }],
      .op (.div2) (.c 0x0000000000000000#64) (.n 33) (.n 30),
      .op (.rem2) (.c 0x0000000000000000#64) (.n 33) (.n 30),
      .op (.ltu) (.c 0x0000000000000000#64) (.n 30) (.c 0x0000000000000000#64),
      .assert (.n 36),
      .assert (.n 22)],
    outs := [.c 0x0000000000000001#64, .n 35] })

def remHighJob : Job := {job with steps := 36, path := [true, true, true, true, true, true, false]}
def remHighCert : Contract × Fn :=
  (pathContract [(.reg 0, .out 0), (.reg 2, .out 1), (.reg 1, .any), (.reg 4, .ptr 0 0x0000000000000008#64), (.reg 6, .any), (.reg 7, .inp 2), (.reg 8, .any), (.reg 9, .any), (.reg 11, .any), (.reg 16, .any), (.reg 17, .any), (.reg 18, .any), (.reg 19, .any)],
   {nIn := 3, body :=
     [.cat [{ src := .n 1, lo := 0, len := 32 }],
      .op (.eqz) (.n 3) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 4) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 5),
      .cat [{ src := .n 2, lo := 0, len := 8 }],
      .op (.sub) (.n 6) (.c 0x000000000000006e#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 7, lo := 0, len := 8 }],
      .op (.eqz) (.n 8) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 9) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 10),
      .op (.sub) (.n 6) (.c 0x0000000000000070#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 11, lo := 0, len := 8 }],
      .op (.eqz) (.n 12) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 13) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 14),
      .op (.sub) (.n 6) (.c 0x000000000000006d#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 15, lo := 0, len := 8 }],
      .op (.eqz) (.n 16) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 17) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 18),
      .cat [{ src := .n 0, lo := 0, len := 32 }],
      .op (.sub) (.c 0x0000000000000000#64) (.n 19) (.c 0x0000000000000000#64),
      .op (.sub) (.n 19) (.c 0x0000000080000000#64) (.c 0x0000000000000000#64),
      .op (.borrow 32) (.n 0) (.c 0x0000000080000000#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 20, lo := 0, len := 32 }],
      .op (.mux) (.n 22) (.n 19) (.n 23),
      .op (.sub) (.c 0x0000000000000000#64) (.n 3) (.c 0x0000000000000000#64),
      .op (.sub) (.n 3) (.c 0x0000000080000000#64) (.c 0x0000000000000000#64),
      .op (.borrow 32) (.n 1) (.c 0x0000000080000000#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 25, lo := 0, len := 32 }],
      .op (.mux) (.n 27) (.n 3) (.n 28),
      .cat [{ src := .n 29, lo := 0, len := 32 }],
      .op (.eqz) (.n 30) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 31) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 32),
      .assert (.n 18),
      .cat [{ src := .n 24, lo := 0, len := 32 }],
      .op (.div2) (.c 0x0000000000000000#64) (.n 33) (.n 30),
      .op (.rem2) (.c 0x0000000000000000#64) (.n 33) (.n 30),
      .op (.ltu) (.c 0x0000000000000000#64) (.n 30) (.c 0x0000000000000000#64),
      .assert (.n 36),
      .op (.eqz) (.n 22) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 37),
      .cat [{ src := .n 35, lo := 0, len := 32 }],
      .op (.sub) (.c 0x0000000000000000#64) (.n 38) (.c 0x0000000000000000#64),
      .cat [{ src := .n 39, lo := 0, len := 32 }]],
    outs := [.c 0x0000000000000001#64, .n 40] })

def quotSameJob : Job := {job with steps := 43, path := [true, true, true, false, true, true, false, true]}
def quotSameCert : Contract × Fn :=
  (pathContract [(.reg 0, .out 0), (.reg 2, .out 1), (.reg 1, .any), (.reg 4, .ptr 0 0x0000000000000008#64), (.reg 6, .any), (.reg 7, .any), (.reg 8, .any), (.reg 9, .any), (.reg 11, .any), (.reg 16, .any), (.reg 17, .any), (.reg 18, .any), (.reg 19, .any)],
   {nIn := 3, body :=
     [.cat [{ src := .n 1, lo := 0, len := 32 }],
      .op (.eqz) (.n 3) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 4) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 5),
      .cat [{ src := .n 2, lo := 0, len := 8 }],
      .op (.sub) (.n 6) (.c 0x000000000000006e#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 7, lo := 0, len := 8 }],
      .op (.eqz) (.n 8) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 9) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 10),
      .op (.sub) (.n 6) (.c 0x0000000000000070#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 11, lo := 0, len := 8 }],
      .op (.eqz) (.n 12) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 13) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 14),
      .op (.sub) (.n 6) (.c 0x000000000000006d#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 15, lo := 0, len := 8 }],
      .op (.eqz) (.n 16) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 17) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 18) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 19),
      .cat [{ src := .n 0, lo := 0, len := 32 }],
      .op (.sub) (.n 20) (.c 0x0000000080000000#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 21, lo := 0, len := 32 }],
      .op (.eqz) (.n 22) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 23) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 24),
      .op (.sub) (.c 0x0000000000000000#64) (.n 20) (.c 0x0000000000000000#64),
      .op (.borrow 32) (.n 0) (.c 0x0000000080000000#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 25, lo := 0, len := 32 }],
      .op (.mux) (.n 26) (.n 20) (.n 27),
      .op (.sub) (.c 0x0000000000000000#64) (.n 3) (.c 0x0000000000000000#64),
      .op (.sub) (.n 3) (.c 0x0000000080000000#64) (.c 0x0000000000000000#64),
      .op (.borrow 32) (.n 1) (.c 0x0000000080000000#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 29, lo := 0, len := 32 }],
      .op (.mux) (.n 31) (.n 3) (.n 32),
      .cat [{ src := .n 33, lo := 0, len := 32 }],
      .op (.eqz) (.n 34) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 35) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 36),
      .op (.eqz) (.n 18) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 37),
      .cat [{ src := .n 28, lo := 0, len := 32 }],
      .op (.div2) (.c 0x0000000000000000#64) (.n 38) (.n 34),
      .op (.rem2) (.c 0x0000000000000000#64) (.n 38) (.n 34),
      .op (.ltu) (.c 0x0000000000000000#64) (.n 34) (.c 0x0000000000000000#64),
      .assert (.n 41),
      .op (.eqz) (.n 26) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 31) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.sub) (.n 42) (.n 43) (.c 0x0000000000000000#64),
      .cat [{ src := .n 44, lo := 0, len := 32 }],
      .op (.eqz) (.n 45) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 46)],
    outs := [.c 0x0000000000000001#64, .n 39] })

def quotOppositeJob : Job := {job with steps := 45, path := [true, true, true, false, true, true, false, false]}
def quotOppositeCert : Contract × Fn :=
  (pathContract [(.reg 0, .out 0), (.reg 2, .out 1), (.reg 1, .any), (.reg 4, .ptr 0 0x0000000000000008#64), (.reg 6, .any), (.reg 7, .any), (.reg 8, .any), (.reg 9, .any), (.reg 11, .any), (.reg 16, .any), (.reg 17, .any), (.reg 18, .any), (.reg 19, .any)],
   {nIn := 3, body :=
     [.cat [{ src := .n 1, lo := 0, len := 32 }],
      .op (.eqz) (.n 3) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 4) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 5),
      .cat [{ src := .n 2, lo := 0, len := 8 }],
      .op (.sub) (.n 6) (.c 0x000000000000006e#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 7, lo := 0, len := 8 }],
      .op (.eqz) (.n 8) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 9) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 10),
      .op (.sub) (.n 6) (.c 0x0000000000000070#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 11, lo := 0, len := 8 }],
      .op (.eqz) (.n 12) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 13) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 14),
      .op (.sub) (.n 6) (.c 0x000000000000006d#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 15, lo := 0, len := 8 }],
      .op (.eqz) (.n 16) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 17) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 18) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 19),
      .cat [{ src := .n 0, lo := 0, len := 32 }],
      .op (.sub) (.n 20) (.c 0x0000000080000000#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 21, lo := 0, len := 32 }],
      .op (.eqz) (.n 22) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 23) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 24),
      .op (.sub) (.c 0x0000000000000000#64) (.n 20) (.c 0x0000000000000000#64),
      .op (.borrow 32) (.n 0) (.c 0x0000000080000000#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 25, lo := 0, len := 32 }],
      .op (.mux) (.n 26) (.n 20) (.n 27),
      .op (.sub) (.c 0x0000000000000000#64) (.n 3) (.c 0x0000000000000000#64),
      .op (.sub) (.n 3) (.c 0x0000000080000000#64) (.c 0x0000000000000000#64),
      .op (.borrow 32) (.n 1) (.c 0x0000000080000000#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 29, lo := 0, len := 32 }],
      .op (.mux) (.n 31) (.n 3) (.n 32),
      .cat [{ src := .n 33, lo := 0, len := 32 }],
      .op (.eqz) (.n 34) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 35) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 36),
      .op (.eqz) (.n 18) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 37),
      .cat [{ src := .n 28, lo := 0, len := 32 }],
      .op (.div2) (.c 0x0000000000000000#64) (.n 38) (.n 34),
      .op (.rem2) (.c 0x0000000000000000#64) (.n 38) (.n 34),
      .op (.ltu) (.c 0x0000000000000000#64) (.n 34) (.c 0x0000000000000000#64),
      .assert (.n 41),
      .op (.eqz) (.n 26) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 31) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.sub) (.n 42) (.n 43) (.c 0x0000000000000000#64),
      .cat [{ src := .n 44, lo := 0, len := 32 }],
      .op (.eqz) (.n 45) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 46) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 47),
      .cat [{ src := .n 39, lo := 0, len := 32 }],
      .op (.sub) (.c 0x0000000000000000#64) (.n 48) (.c 0x0000000000000000#64),
      .cat [{ src := .n 49, lo := 0, len := 32 }]],
    outs := [.c 0x0000000000000001#64, .n 50] })

def minOppositeJob : Job := {job with steps := 47, path := [true, true, true, false, false, true, true, false, false]}
def minOppositeCert : Contract × Fn :=
  (pathContract [(.reg 0, .out 0), (.reg 2, .out 1), (.reg 1, .any), (.reg 4, .ptr 0 0x0000000000000008#64), (.reg 6, .any), (.reg 7, .any), (.reg 8, .any), (.reg 9, .any), (.reg 11, .any), (.reg 16, .any), (.reg 17, .any), (.reg 18, .any), (.reg 19, .any)],
   {nIn := 3, body :=
     [.cat [{ src := .n 1, lo := 0, len := 32 }],
      .op (.eqz) (.n 3) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 4) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 5),
      .cat [{ src := .n 2, lo := 0, len := 8 }],
      .op (.sub) (.n 6) (.c 0x000000000000006e#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 7, lo := 0, len := 8 }],
      .op (.eqz) (.n 8) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 9) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 10),
      .op (.sub) (.n 6) (.c 0x0000000000000070#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 11, lo := 0, len := 8 }],
      .op (.eqz) (.n 12) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 13) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 14),
      .op (.sub) (.n 6) (.c 0x000000000000006d#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 15, lo := 0, len := 8 }],
      .op (.eqz) (.n 16) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 17) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 18) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 19),
      .cat [{ src := .n 0, lo := 0, len := 32 }],
      .op (.sub) (.n 20) (.c 0x0000000080000000#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 21, lo := 0, len := 32 }],
      .op (.eqz) (.n 22) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 23) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 24) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 25),
      .op (.sub) (.n 3) (.c 0x00000000ffffffff#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 26, lo := 0, len := 32 }],
      .op (.eqz) (.n 27) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 28) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 29),
      .op (.sub) (.c 0x0000000000000000#64) (.n 20) (.c 0x0000000000000000#64),
      .op (.borrow 32) (.n 0) (.c 0x0000000080000000#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 30, lo := 0, len := 32 }],
      .op (.mux) (.n 31) (.n 20) (.n 32),
      .op (.sub) (.c 0x0000000000000000#64) (.n 3) (.c 0x0000000000000000#64),
      .op (.sub) (.n 3) (.c 0x0000000080000000#64) (.c 0x0000000000000000#64),
      .op (.borrow 32) (.n 1) (.c 0x0000000080000000#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 34, lo := 0, len := 32 }],
      .op (.mux) (.n 36) (.n 3) (.n 37),
      .cat [{ src := .n 38, lo := 0, len := 32 }],
      .op (.eqz) (.n 39) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 40) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 41),
      .op (.eqz) (.n 18) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 42),
      .cat [{ src := .n 33, lo := 0, len := 32 }],
      .op (.div2) (.c 0x0000000000000000#64) (.n 43) (.n 39),
      .op (.rem2) (.c 0x0000000000000000#64) (.n 43) (.n 39),
      .op (.ltu) (.c 0x0000000000000000#64) (.n 39) (.c 0x0000000000000000#64),
      .assert (.n 46),
      .op (.eqz) (.n 31) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 36) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.sub) (.n 47) (.n 48) (.c 0x0000000000000000#64),
      .cat [{ src := .n 49, lo := 0, len := 32 }],
      .op (.eqz) (.n 50) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 51) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 52),
      .cat [{ src := .n 44, lo := 0, len := 32 }],
      .op (.sub) (.c 0x0000000000000000#64) (.n 53) (.c 0x0000000000000000#64),
      .cat [{ src := .n 54, lo := 0, len := 32 }]],
    outs := [.c 0x0000000000000001#64, .n 55] })

def minSameJob : Job := {job with steps := 45, path := [true, true, true, false, false, true, true, false, true]}
def minSameCert : Contract × Fn :=
  (pathContract [(.reg 0, .out 0), (.reg 2, .out 1), (.reg 1, .any), (.reg 4, .ptr 0 0x0000000000000008#64), (.reg 6, .any), (.reg 7, .any), (.reg 8, .any), (.reg 9, .any), (.reg 11, .any), (.reg 16, .any), (.reg 17, .any), (.reg 18, .any), (.reg 19, .any)],
   {nIn := 3, body :=
     [.cat [{ src := .n 1, lo := 0, len := 32 }],
      .op (.eqz) (.n 3) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 4) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 5),
      .cat [{ src := .n 2, lo := 0, len := 8 }],
      .op (.sub) (.n 6) (.c 0x000000000000006e#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 7, lo := 0, len := 8 }],
      .op (.eqz) (.n 8) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 9) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 10),
      .op (.sub) (.n 6) (.c 0x0000000000000070#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 11, lo := 0, len := 8 }],
      .op (.eqz) (.n 12) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 13) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 14),
      .op (.sub) (.n 6) (.c 0x000000000000006d#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 15, lo := 0, len := 8 }],
      .op (.eqz) (.n 16) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 17) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 18) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 19),
      .cat [{ src := .n 0, lo := 0, len := 32 }],
      .op (.sub) (.n 20) (.c 0x0000000080000000#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 21, lo := 0, len := 32 }],
      .op (.eqz) (.n 22) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 23) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 24) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 25),
      .op (.sub) (.n 3) (.c 0x00000000ffffffff#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 26, lo := 0, len := 32 }],
      .op (.eqz) (.n 27) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 28) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 29),
      .op (.sub) (.c 0x0000000000000000#64) (.n 20) (.c 0x0000000000000000#64),
      .op (.borrow 32) (.n 0) (.c 0x0000000080000000#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 30, lo := 0, len := 32 }],
      .op (.mux) (.n 31) (.n 20) (.n 32),
      .op (.sub) (.c 0x0000000000000000#64) (.n 3) (.c 0x0000000000000000#64),
      .op (.sub) (.n 3) (.c 0x0000000080000000#64) (.c 0x0000000000000000#64),
      .op (.borrow 32) (.n 1) (.c 0x0000000080000000#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 34, lo := 0, len := 32 }],
      .op (.mux) (.n 36) (.n 3) (.n 37),
      .cat [{ src := .n 38, lo := 0, len := 32 }],
      .op (.eqz) (.n 39) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 40) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 41),
      .op (.eqz) (.n 18) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 42),
      .cat [{ src := .n 33, lo := 0, len := 32 }],
      .op (.div2) (.c 0x0000000000000000#64) (.n 43) (.n 39),
      .op (.rem2) (.c 0x0000000000000000#64) (.n 43) (.n 39),
      .op (.ltu) (.c 0x0000000000000000#64) (.n 39) (.c 0x0000000000000000#64),
      .assert (.n 46),
      .op (.eqz) (.n 31) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 36) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.sub) (.n 47) (.n 48) (.c 0x0000000000000000#64),
      .cat [{ src := .n 49, lo := 0, len := 32 }],
      .op (.eqz) (.n 50) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 51)],
    outs := [.c 0x0000000000000001#64, .n 44] })

def overflowJob : Job := {job with steps := 16, path := [true, true, true, false, false, false]}
def overflowCert : Contract × Fn :=
  (pathContract [(.reg 0, .out 0), (.reg 2, .out 1), (.reg 1, .any), (.reg 4, .ptr 0 0x0000000000000008#64), (.reg 6, .any), (.reg 7, .inp 2), (.reg 16, .c 0x0000000000000000#64), (.reg 17, .c 0x0000000000000001#64), (.reg 18, .c 0x0000000000000000#64), (.reg 19, .c 0x0000000000000000#64)],
   {nIn := 3, body :=
     [.cat [{ src := .n 1, lo := 0, len := 32 }],
      .op (.eqz) (.n 3) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 4) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 5),
      .cat [{ src := .n 2, lo := 0, len := 8 }],
      .op (.sub) (.n 6) (.c 0x000000000000006e#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 7, lo := 0, len := 8 }],
      .op (.eqz) (.n 8) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 9) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 10),
      .op (.sub) (.n 6) (.c 0x0000000000000070#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 11, lo := 0, len := 8 }],
      .op (.eqz) (.n 12) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 13) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 14),
      .op (.sub) (.n 6) (.c 0x000000000000006d#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 15, lo := 0, len := 8 }],
      .op (.eqz) (.n 16) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 17) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 18) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 19),
      .cat [{ src := .n 0, lo := 0, len := 32 }],
      .op (.sub) (.n 20) (.c 0x0000000080000000#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 21, lo := 0, len := 32 }],
      .op (.eqz) (.n 22) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 23) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 24) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 25),
      .op (.sub) (.n 3) (.c 0x00000000ffffffff#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 26, lo := 0, len := 32 }],
      .op (.eqz) (.n 27) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 28) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 29) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 30)],
    outs := [.c 0x0000000000000000#64, .n 1] })

def unsignedQuotJob : Job := {job with steps := 13, path := [true, false]}
def unsignedQuotCert : Contract × Fn :=
  (pathContract [(.reg 0, .out 0), (.reg 2, .out 1), (.reg 1, .any), (.reg 4, .ptr 0 0x0000000000000008#64), (.reg 6, .any), (.reg 7, .inp 2), (.reg 11, .any), (.reg 16, .any), (.reg 17, .any), (.reg 18, .any), (.reg 19, .any)],
   {nIn := 3, body :=
     [.cat [{ src := .n 1, lo := 0, len := 32 }],
      .op (.eqz) (.n 3) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 4) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 5),
      .cat [{ src := .n 2, lo := 0, len := 8 }],
      .op (.sub) (.n 6) (.c 0x000000000000006e#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 7, lo := 0, len := 8 }],
      .op (.eqz) (.n 8) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 9) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 10) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 11),
      .cat [{ src := .n 0, lo := 0, len := 32 }],
      .op (.div2) (.c 0x0000000000000000#64) (.n 12) (.n 3),
      .op (.rem2) (.c 0x0000000000000000#64) (.n 12) (.n 3),
      .op (.ltu) (.c 0x0000000000000000#64) (.n 3) (.c 0x0000000000000000#64),
      .assert (.n 15)],
    outs := [.c 0x0000000000000001#64, .n 13] })

def unsignedRemJob : Job := {job with steps := 14, path := [true, true, false]}
def unsignedRemCert : Contract × Fn :=
  (pathContract [(.reg 0, .out 0), (.reg 2, .out 1), (.reg 1, .any), (.reg 4, .ptr 0 0x0000000000000008#64), (.reg 6, .any), (.reg 7, .inp 2), (.reg 11, .any), (.reg 16, .any), (.reg 17, .any), (.reg 18, .any), (.reg 19, .any)],
   {nIn := 3, body :=
     [.cat [{ src := .n 1, lo := 0, len := 32 }],
      .op (.eqz) (.n 3) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 4) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 5),
      .cat [{ src := .n 2, lo := 0, len := 8 }],
      .op (.sub) (.n 6) (.c 0x000000000000006e#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 7, lo := 0, len := 8 }],
      .op (.eqz) (.n 8) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 9) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 10),
      .op (.sub) (.n 6) (.c 0x0000000000000070#64) (.c 0x0000000000000000#64),
      .cat [{ src := .n 11, lo := 0, len := 8 }],
      .op (.eqz) (.n 12) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 13) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .op (.eqz) (.n 14) (.c 0x0000000000000000#64) (.c 0x0000000000000000#64),
      .assert (.n 15),
      .cat [{ src := .n 0, lo := 0, len := 32 }],
      .op (.div2) (.c 0x0000000000000000#64) (.n 16) (.n 3),
      .op (.rem2) (.c 0x0000000000000000#64) (.n 16) (.n 3),
      .op (.ltu) (.c 0x0000000000000000#64) (.n 3) (.c 0x0000000000000000#64),
      .assert (.n 19)],
    outs := [.c 0x0000000000000001#64, .n 18] })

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

def clobbers : List Loc := [0,1,2,4,6,7,8,9,11,16,17,18,19]

def shape (c : Contract) : Prop :=
  c.entry = 0 ∧ c.regions = job.regions ∧ c.aligns = [] ∧ c.pre = job.pre ∧
  c.exit = .inp 3 ∧
  [(.reg 0,.out 0),(.reg 2,.out 1),(.reg 4,.ptr 0 8)].all (c.post.contains ·) = true ∧
  c.post.all (fun e => match e.1 with
    | .reg l => clobbers.contains l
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
  have place p (hp : p ∈ [(.reg 0,.out 0),(.reg 2,.out 1),(.reg 4,.ptr 0 8)]) :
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
    apply post.regs
    intro v hv
    have t := List.all_eq_true.mp touched (.reg l,v) hv
    simp [hl] at t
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


end ProcessorDivision32
