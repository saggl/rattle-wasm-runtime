# SPDX-License-Identifier: Apache-2.0
"""Build and audit the pinned x86 Sail correspondence without the Arm model."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

from lean_proof import check_assumptions
from processor_model import baseline, extension
from processor_proof import (
    argument_sources, call_sources, check_statement, constant_sources, leb128_sources, immediate_sources, comparison_sources, copy_sources,
    copy_statement_mutations, copy_code_mutations, division_sources,
    heap_sources, heap_statement_mutations, lookup_sources, relocation_sources, resize_sources,
    resize_heap_statement_mutations, resize_wrapper_sources, resize_wrapper_statement_mutations,
    slots_sources, slots_allocate_statement_mutations, unary_sources, vector_copy_sources,
    vector_copy_statement_mutations, vector_copy_code_mutations,
    large_copy_sources, large_copy_statement_mutations, large_copy_code_mutations,
    copy_loop_statement_mutations, copy_loop_code_mutations,
    copy_wide_statement_mutations, copy_wide_code_mutations, copy_wide_body_statement_mutations,
    clone_wide_statement_mutations, clone_size_mutations, clone_capacity_statement_mutations, clone_allocate_statement_mutations,
    copy_return_sources, copy_return_statement_mutations, copy_finish_statement_mutations,
    copy_body_statement_mutations, copy_body_code_mutations,
    clone_enter_statement_mutations, clone_enter_room_mutations,
    clone_within_statement_mutations, clone_within_code_mutations,
    clone_zero_statement_mutations, clone_reserve_code_mutations,
)
from replay import check_exported


def generated(models, records):
    expected = dict(line.split()[:2] for line in records.read_text().splitlines())
    for name in ("x86", "lean-sail"):
        # Match find | LC_ALL=C sort: sort whole paths, not Path components.
        paths = sorted((models / name).rglob("*.lean"), key=lambda p: str(p).encode())
        if not paths:
            raise ValueError(f"Missing generated Lean files: {models / name}")
        digest = hashlib.sha256()
        for path in paths:
            digest.update(path.read_bytes())
        if digest.hexdigest() != expected[name]:
            raise ValueError(f"Generated {name} differs from the pinned upstream digest")
        print(f"Verified generated {name}: {digest.hexdigest()}", flush=True)


def link(path, target):
    if path.is_symlink() and path.resolve() == target.resolve():
        return
    if path.exists() or path.is_symlink():
        raise ValueError(f"Refusing to replace unrelated path: {path}")
    path.symlink_to(target)


def report(model, models, work, env, expected_path, extended):
    sail = model / "sail"
    parts = []
    for name in ["X86Ext.lean", *[f"SailX86/{n}.lean" for n in
                 ("WP", "Relation", "Step", "Whole", "Call", "Reads")], "SailX86/encodings.txt"]:
        digest = hashlib.sha256((sail / name).read_bytes()).hexdigest()
        parts.append(f"{digest}  {name}\n")
    bypass = re.compile(r"\b(?:phys_read|phys_write|__read_mem|__write_mem|PT_Execute)\b")
    for path in sorted((models / "x86/X86").glob("*.lean")):
        count = sum(bool(bypass.search(line)) for line in path.read_text().splitlines())
        if count:
            parts.append(f".lake/models/x86/X86/{path.name}:{count}\n")

    def lean(source):
        return subprocess.check_output(["lake", "env", "lean", "--stdin"], input=source,
                                       cwd=work, env=env, text=True)

    parts.append(lean("import Isa.Fetch\n#eval (Isa.X86.legacyRows.length, "
                      "Isa.X86.vexRows.length, Isa.X86.evexRows.length)\n"))
    groups = [line.split() for line in (sail / "theorems.txt").read_text().splitlines()
              if line.startswith("SailX86.")]
    if extended:
        groups.append(["SailX86.AluInc", "SailX86", "cmpImmByte", "testRegByte"])
        groups.append(["SailX86.CompiledMove", "SailX86", "movupsLoad", "movupsStore"])
        groups.append(["SailX86.MvDqu", "SailX86", "vexUpsLoad", "vexUpsStore"])
        groups.append(["SailX86.MixedOther", "SailX86", "vAndps"])
        groups.append(["SailX86.CompiledMul", "SailX86", "div32"])
        groups.append(["SailX86.RarePop", "SailX86", "tzcnt64", "lzcntF"])
        groups.append(["SailX86.MasksMsk", "SailX86", "vMovmskpd"])
        groups.append(["SailX86.Float", "SailX86.Fp", "components"])
    names = [f"{space}.{name}" for _, space, *ns in groups for name in ns]
    parts.append(lean("import SailX86.Closing\nimport SailX86.Encodings\n"
                      "#print SailX86.twoBlocks\n" + "".join(f"#check {n}\n" for n in names)))
    for module, space, *ns in groups:
        qualified = [f"{space}.{n}" for n in ns]
        assumptions = lean(f"import {module}\n" + "".join(f"#print axioms {n}\n" for n in qualified))
        check_assumptions(qualified, assumptions)
        parts.append(assumptions)
    actual = "".join(parts)
    (work / "sail-report-x86.txt").write_text(actual)
    expected = expected_path.read_text()
    if actual != expected:
        raise ValueError(f"Sail statement/axiom report differs; inspect {work / 'sail-report-x86.txt'}")
    print(f"Matched {'extended' if extended else 'upstream'} statement and axiom report for {len(names)} theorems", flush=True)
    return names


def check_constant_statements(env, work):
    check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, "SailConstantClaims", [
        ("(T : SailX86.Setup) (σ : SailX86.St)", "(T : SailX86.Setup) (σ : SailX86.St) (_fixed : base = 0)"),
        ("(_room : Room s xs)", "(_room : True)"),
        ("(_code : CodeSeparate base s xs)", "(_code : True)"),
        ("(_relation : SailX86.Rel T s σ)", "(_relation : True)"),
        ("(_pages : SailX86.Pages T (ProcessorRun.image bs) base)", "(_pages : True)"),
        ("(a-base).toNat < bs.length", "(a-base).toNat < bs.length-1"),
        ("→ SailX86.Has σ s.mem a", "→ True"),
        ("(_access : ∀ e, Allowed s xs e → SailX86.Allowed T e)", "(_access : True)"),
        ("base.toNat+bs.length+14", "base.toNat+bs.length"),
        ("2^21 ≤ low s xs", "2^21 ≤ low s xs+8"),
        ("(s.reg 4).toNat+8 ≤ 2^22", "(s.reg 4).toNat ≤ 2^22"),
        ("(s.reg 15).toNat+32*frames xs", "(s.reg 15).toNat+16*frames xs"),
        ("a.toNat < 2^22", "a.toNat ≤ 2^22"),
        ("[Loc.cf,Loc.zf,Loc.sf,Loc.of]", "[Loc.cf,Loc.zf,Loc.sf]"),
        ("(s.reg l).toNat < 2)", "(s.reg l).toNat < 3)"),
        ("(s.reg Loc.mxcsr).toNat < 2^16", "(s.reg Loc.mxcsr).toNat < 2^17"),
    ], work)



def check_leb128_statements(env, work):
    check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, "SailLeb128Claims", [
        ('(T : SailX86.Setup) (σ : SailX86.St)', '(T : SailX86.Setup) (σ : SailX86.St) (_fixed : base = 0)'),
        ('(_bound : (s.reg 2).toNat ≤ 2^32)', '(_bound : (s.reg 2).toNat ≤ 2^33)'),
        ('(_bits : (s.reg 2).toNat ≤ 128^(depth+1))', '(_bits : (s.reg 2).toNat ≤ 128^depth)'),
        ('(_room : Room s depth)', '(_room : True)'),
        ('(_sep : Separate s xs depth)', '(_sep : True)'),
        ('(_code : CodeSeparate base s depth)', '(_code : True)'),
        ('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
        ('(_pages : SailX86.Pages T (ProcessorRun.image bs) base)', '(_pages : True)'),
        ('(a-base).toNat < bs.length', '(a-base).toNat < bs.length-1'),
        ('→ SailX86.Has σ s.mem a', '→ True'),
        ('(_access : ∀ e, Allowed s xs depth e → SailX86.Allowed T e)', '(_access : True)'),
        ('Result s out xs depth', 'Result s out xs (depth+1)'),
        ('SailX86.Rel T out τ', 'SailX86.Rel T s τ'),
    ], work)
    check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, "SailLeb128HostedClaims", [
        ('(xs : List Byte) (depth : Nat)', '(xs : List Byte) (depth : Nat) (_fixed : base = 0)'),
        ('(_bound : (s.reg 2).toNat ≤ 2^32)', '(_bound : (s.reg 2).toNat ≤ 2^33)'),
        ('(_bits : (s.reg 2).toNat ≤ 128^(depth+1))', '(_bits : (s.reg 2).toNat ≤ 128^depth)'),
        ('(_loaded : (ProcessorRun.image bs).In base s.mem)', '(_loaded : True)'),
        ('(_pc : s.rip = base)', '(_pc : s.rip = base+1)'),
        ('(_length : (s.reg 6).toNat = xs.length)', '(_length : (s.reg 7).toNat = xs.length)'),
        ('(_sep : Separate s xs depth)', '(_sep : True)'),
        ('(_bytes : Bytes s.mem (s.reg 7) xs)', '(_bytes : Bytes s.mem (s.reg 6) xs)'),
        ('base.toNat+bs.length+14', 'base.toNat+bs.length'),
        ('2^21 ≤ low s depth', '2^21 ≤ low s depth+8'),
        ('(s.reg 4).toNat+8 ≤ 2^22', '(s.reg 4).toNat ≤ 2^22'),
        ('(s.reg 15).toNat+32*(depth+1)', '(s.reg 15).toNat+16*(depth+1)'),
        ('a.toNat < 2^22', 'a.toNat ≤ 2^22'),
        ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
        ('(s.reg l).toNat < 2)', '(s.reg l).toNat < 3)'),
        ('(s.reg Loc.mxcsr).toNat < 2^16', '(s.reg Loc.mxcsr).toNat < 2^17'),
        ('Result s out xs depth', 'Result s out xs (depth+1)'),
        ('SailX86.Rel T out τ', 'SailX86.Rel T s τ'),
    ], work)


def check_immediate_statements(env, work):
    check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, "SailImmediateClaims", [
        ('(σ : SailX86.St)', '(σ : SailX86.St) (_fixed : base = 0)'),
        ('(_loaded : (ProcessorRun.image bs).In base s.mem)', '(_loaded : True)'),
        ('(_decoder : (ProcessorRun.image ProcessorLeb128.bs).In (target base) s.mem)', '(_decoder : True)'),
        ('(_pc : s.rip = base)', '(_pc : s.rip = base+1)'),
        ('(_len : (length s).toNat = xs.length)', '(_len : (pointer s).toNat = xs.length)'),
        ('(_room : Room s)', '(_room : True)'),
        ('(_sep : Separate s xs)', '(_sep : True)'),
        ('(_bytes : Bytes s.mem (pointer s) xs)', '(_bytes : Bytes s.mem (length s) xs)'),
        ('(_code : CodeSeparate s base bs)', '(_code : True)'),
        ('(_callee : CodeSeparate s (target base) ProcessorLeb128.bs)', '(_callee : True)'),
        ('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
        ('(_pages : SailX86.Pages T (img base s) (target base))', '(_pages : True)'),
        ('(a-target base).toNat < 50039', '(a-target base).toNat < 50038'),
        ('→ SailX86.Has σ s.mem a', '→ True'),
        ('(_access : ∀ e, Allowed s xs e → SailX86.Allowed T e)', '(_access : True)'),
        ('Result base s out xs', 'Result (base+1) s out xs'),
        ('SailX86.Rel T out τ', 'SailX86.Rel T s τ'),
    ], work)
    check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, "SailImmediateHostedClaims", [
        ('(xs : List Byte)', '(xs : List Byte) (_fixed : base = 0)'),
        ('(_loaded : (ProcessorRun.image bs).In base s.mem)', '(_loaded : True)'),
        ('(_decoder : (ProcessorRun.image ProcessorLeb128.bs).In (target base) s.mem)', '(_decoder : True)'),
        ('(_pc : s.rip = base)', '(_pc : s.rip = base+1)'),
        ('(_len : (length s).toNat = xs.length)', '(_len : (pointer s).toNat = xs.length)'),
        ('(_sep : Separate s xs)', '(_sep : True)'),
        ('(_bytes : Bytes s.mem (pointer s) xs)', '(_bytes : Bytes s.mem (length s) xs)'),
        ('(target base).toNat+50039+14', '(target base).toNat+50039'),
        ('2^21 ≤ (s.reg 4).toNat-160', '2^21 ≤ (s.reg 4).toNat-128'),
        ('(s.reg 4).toNat+169 ≤ 2^22', '(s.reg 4).toNat+168 ≤ 2^22'),
        ('(s.reg 15).toNat+160', '(s.reg 15).toNat+128'),
        ('a.toNat < 2^22', 'a.toNat ≤ 2^22'),
        ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
        ('(s.reg l).toNat < 2)', '(s.reg l).toNat < 3)'),
        ('(s.reg Loc.mxcsr).toNat < 2^16', '(s.reg Loc.mxcsr).toNat < 2^17'),
        ('Result base s out xs', 'Result (base+1) s out xs'),
        ('SailX86.Rel T out τ', 'SailX86.Rel T s τ'),
    ], work)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--model", type=Path, required=True, help="pinned processor note's lean directory")
    parser.add_argument("--models", type=Path, required=True, help="patched generated x86 and lean-sail directories")
    parser.add_argument("--work", type=Path, required=True, help="dedicated persistent build directory")
    parser.add_argument("--replay", action="store_true", help="also replay all Compose and SailX86 modules with leanchecker")
    parser.add_argument("--extension", "--byte-extension", dest="extension", type=Path, help="cache for the pinned model plus reviewed processor patch")
    parser.add_argument("--exporter", type=Path,
                        help="replay all reported Sail claims with lean4export and con-leche (requires --extension)")
    args = parser.parse_args()
    if args.exporter and not args.extension:
        parser.error("--exporter requires --extension")
    model, models, work = (p.resolve() for p in (args.model, args.models, args.work))
    version = subprocess.check_output(["lean", "--version"], text=True)
    if not version.startswith("Lean (version 4.34.1,"):
        raise ValueError(f"Expected Lean 4.34.1, got {version.strip()}")
    baseline(model)
    expected = model.parent / "results/sail-report-x86.txt"
    if args.extension:
        model = extension(model, args.extension)
        expected = Path(__file__).with_name("sail-extended-report.txt")
    generated(models, model / "sail/generated.txt")
    work.mkdir(parents=True, exist_ok=True)
    for name in ("Compose", "SailX86", "X86Ext.lean"):
        link(work / name, model / "sail" / name)
    (work / "lean-toolchain").write_text((model / "lean-toolchain").read_text())
    config = ['name = "sail_x86_check"', 'defaultTargets = ["SailX86"]',
              'weakLeanArgs = ["--tstack=65520"]', 'leanOptions = {linter.all = false}']
    for name, path in [("isa", model), ("Sail", models / "lean-sail"), ("x86", models / "x86")]:
        config.append(f"\n[[require]]\nname = {json.dumps(name)}\npath = {json.dumps(str(path))}")
    for name in ("Compose", "SailX86"):
        config.append(f'\n[[lean_lib]]\nname = "{name}"\nglobs = ["{name}.+"]')
    runtime = {}
    runtime_modules = ["SailUnary", "SailDivision32", "SailDivision64", "SailComparison", "SailRelocate", "SailArguments", "SailResolution", "SailGlobal", "SailCall", "SailSlots", "SailResize", "SailResizeEnter", "SailHeap", "SailResizeHeap", "SailResizeOrAbortAllocate", "SailSlotsAllocate", "SailCopy", "SailCopyVector", "SailCopyLarge", "SailCopyLoop", "SailCopyWide", "SailCopyWideBody", "SailCopyReturn", "SailCopyFinish", "SailCopyBody", "SailCloneEnter", "SailCloneWithin", "SailCloneWide", "SailCloneCapacity", "SailCloneAllocate", "SailCloneZero", "SailConstant", "SailLeb128", "SailImmediate"] if args.extension else []
    if args.extension:
        runtime = {**constant_sources(), **leb128_sources(), **immediate_sources(), **unary_sources(), **division_sources(), **comparison_sources(), **relocation_sources(), **argument_sources(), **lookup_sources(), **call_sources(), **slots_sources(), **resize_sources(), **heap_sources(), **resize_wrapper_sources(), **copy_sources(), **vector_copy_sources(), **large_copy_sources(), **copy_return_sources(),
                   **{name: Path(__file__).with_name(f"{name}.lean").read_text()
                      for name in ["ProcessorCopyBody", "ProcessorCloneWithin", "ProcessorCloneWide", "ProcessorCloneCapacity", "ProcessorCloneAllocate", "SailReturn", *runtime_modules]}}
        for name, source in runtime.items():
            (work / f"{name}.lean").write_text(source)
        config.append('\n[[lean_lib]]\nname = "SailRuntime"\n' +
                      f'globs = {json.dumps(list(runtime))}\n' +
                      'leanOptions = {warningAsError = true}')
    (work / "lakefile.toml").write_text("\n".join(config) + "\n")
    env = {**os.environ, "LEAN_NUM_THREADS": "2", "LEAN_STACK_SIZE_KB": "65520",
           "LAKE_ARTIFACT_CACHE": "false"}
    targets = ["Compose", "SailX86", *(["SailRuntime"] if runtime else [])]
    subprocess.run(["lake", "--no-cache", "build", *targets], cwd=work, env=env, check=True)
    claims = report(model, models, work, env, expected, bool(args.extension))
    if args.extension:
        runtime_claims = [f"{m}.{n}" for m in runtime_modules
                          for n in (("enters", "resumes", "enters_hosted", "resumes_hosted")
                                    if m == "SailCall" else
                                    ("result", "hosted", "resumes", "resumes_hosted", "enters", "enters_hosted",
                                     "enters_growth", "growth_hosted")
                                    if m == "SailSlots" else ("result", "hosted"))]
        assumptions = subprocess.check_output(
            ["lake", "env", "lean", "--stdin"], cwd=work, env=env, text=True,
            input="".join(f"import {m}\n" for m in runtime_modules) +
                  "".join(f"#print axioms {n}\n" for n in runtime_claims))
        check_assumptions(runtime_claims, assumptions)
        print(assumptions, end="", flush=True)
        claims += runtime_claims
        check_copy_statements(env, work)
        check_vector_copy_statements(env, work)
        check_large_copy_statements(env, work)
        check_copy_loop_statements(env, work)
        check_copy_wide_statements(env, work)
        check_copy_wide_body_statements(env, work)
        check_copy_return_statements(env, work)
        check_copy_finish_statements(env, work)
        check_copy_body_statements(env, work)
        check_clone_enter_statements(env, work)
        check_clone_within_statements(env, work)
        check_clone_wide_statements(env, work)
        check_clone_capacity_statements(env, work)
        check_clone_allocate_statements(env, work)
        check_clone_zero_statements(env, work)
        check_constant_statements(env, work)
        check_leb128_statements(env, work)
        check_immediate_statements(env, work)
        check_slots_allocate_statements(env, work)
        check_resize_wrapper_statements(env, work)
        check_heap_statements(env, work)
        check_slots_statements(env, work)
        check_call_statements(env, work)
        check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, "SailUnaryClaims", [
            ("bs[k]?", "bs[k+1]?"),
            ("(_pc :", "(_fixed : base = 0) (_pc :"),
            ("(_pc :", "(_small : (s.reg 6).toNat < 2^32) (_pc :"),
            ("base.toNat + 278", "base.toNat + 277"),
            ("(_stackRoom : (s.reg 4).toNat + 8", "(_stackRoom : (s.reg 4).toNat + 7"),
            ("(_relation : SailX86.Rel T s σ)", "(_relation : True)"),
            ("k < 278+14", "k < 278"),
            ("T.can (·.x)", "T.can (·.r)"),
            ("(a-base).toNat < 278", "(a-base).toNat < 277"),
            ("SailX86.Has σ s.mem a)", "True)"),
            ("→ T.can (·.r) a)", "→ T.can (·.x) a)"),
            ("Observer.standard", "[]"),
            ("e.isStore = false", "True"),
            ("e.addr.toNat+e.size ≤", "e.addr.toNat ≤"),
            ("SailX86.Rel T out τ ∧", "True ∧"),
            ("((s.reg 7).toNat % 256)", "((s.reg 7).toNat % 128)"),
            ("(s.reg 6).toNat with", "(s.reg 7).toNat with"),
            ("| none => out.reg 0 = 0", "| none => True"),
            ("| some v => out.reg 0 = 1", "| some v => out.reg 0 = 0"),
            ("(out.reg 2).toNat = v", "(out.reg 1).toNat = v"),
            ("s.mem.word (s.reg 4) 8 0", "s.mem.word (s.reg 4) 4 0"),
            ("out.reg 4 = s.reg 4+8", "out.reg 4 = s.reg 4+16"),
            ("out.mem = s.mem", "True"),
            ("[0,1,2,4,7,8,9,11,16,17,18,19]", "[0,1,2,4,6,7,8,9,11,16,17,18,19]"),
        ], cwd=work)
        check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, "SailUnaryHostedClaims", [
            ("bs[k]?", "bs[k+1]?"),
            ("(_pc :", "(_fixed : base = 0) (_pc :"),
            ("base.toNat + 278 + 14", "base.toNat + 278"),
            ("≤ 2^21)", "≤ 2^22)"),
            ("(_stackRoom : (s.reg 4).toNat + 8", "(_stackRoom : (s.reg 4).toNat + 7"),
            ("≤ 2^22)", "≤ 2^23)"),
            ("[Loc.cf,Loc.zf,Loc.sf,Loc.of]", "[Loc.cf,Loc.zf,Loc.sf]"),
            ("< 2^16)", "< 2^17)"),
            ("SailX86.Rel T s σ ∧", "True ∧"),
            ("k < 278+14", "k < 278"),
            ("Observer.standard", "[]"),
            ("SailX86.Rel T out τ ∧", "True ∧"),
            ("(out.reg 2).toNat = v", "(out.reg 1).toNat = v"),
            ("out.mem = s.mem", "True"),
        ], cwd=work)
        check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, "SailDivision32Claims", [
            ("bs[k]?", "bs[k+1]?"),
            ("(_pc :", "(_fixed : base = 0) (_pc :"),
            ("(_pc :", "(_nonzero : (s.reg 2).toNat % 2^32 ≠ 0) (_pc :"),
            ("(_pc :", "(_small : (s.reg 6).toNat < 2^32) (_pc :"),
            ("base.toNat + 232", "base.toNat + 231"),
            ("(_stackRoom : (s.reg 4).toNat + 8", "(_stackRoom : (s.reg 4).toNat + 7"),
            ("(_relation : SailX86.Rel T s σ)", "(_relation : True)"),
            ("k < 232+14", "k < 232"),
            ("T.can (·.x)", "T.can (·.r)"),
            ("(a-base).toNat < 232", "(a-base).toNat < 231"),
            ("SailX86.Has σ s.mem a)", "True)"),
            ("→ T.can (·.r) a)", "→ T.can (·.x) a)"),
            ("Observer.standard", "[]"),
            ("e.isStore = false", "True"),
            ("e.addr.toNat+e.size ≤", "e.addr.toNat ≤"),
            ("SailX86.Rel T out τ ∧", "True ∧"),
            ("((s.reg 7).toNat % 256)", "((s.reg 7).toNat % 128)"),
            ("RuntimeDivision.divide 32", "RuntimeDivision.divide 64"),
            ("(2^31)", "(2^30)"),
            ("((s.reg 6).toNat % 2^32)", "((s.reg 7).toNat % 2^32)"),
            ("((s.reg 2).toNat % 2^32)", "((s.reg 1).toNat % 2^32)"),
            ("((s.reg 6).toNat % 2^32)", "((s.reg 6).toNat % 2^31)"),
            ("((s.reg 2).toNat % 2^32)", "((s.reg 2).toNat % 2^31)"),
            ("| none => out.reg 0 = 0", "| none => True"),
            ("| some v => out.reg 0 = 1", "| some v => out.reg 0 = 0"),
            ("(out.reg 2).toNat = v", "(out.reg 1).toNat = v"),
            ("s.mem.word (s.reg 4) 8 0", "s.mem.word (s.reg 4) 4 0"),
            ("out.reg 4 = s.reg 4+8", "out.reg 4 = s.reg 4+16"),
            ("out.mem = s.mem", "True"),
            ("[0,1,2,4,6,7,8,9,11,16,17,18,19]", "[0,1,2,3,4,6,7,8,9,11,16,17,18,19]"),
        ], cwd=work)
        check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, "SailDivision32HostedClaims", [
            ("bs[k]?", "bs[k+1]?"),
            ("(_pc :", "(_fixed : base = 0) (_pc :"),
            ("(_pc :", "(_nonzero : (s.reg 2).toNat % 2^32 ≠ 0) (_pc :"),
            ("base.toNat + 232 + 14", "base.toNat + 232"),
            ("≤ 2^21)", "≤ 2^22)"),
            ("(_stackRoom : (s.reg 4).toNat + 8", "(_stackRoom : (s.reg 4).toNat + 7"),
            ("≤ 2^22)", "≤ 2^23)"),
            ("[Loc.cf,Loc.zf,Loc.sf,Loc.of]", "[Loc.cf,Loc.zf,Loc.sf]"),
            ("< 2^16)", "< 2^17)"),
            ("SailX86.Rel T s σ ∧", "True ∧"),
            ("k < 232+14", "k < 232"),
            ("Observer.standard", "[]"),
            ("SailX86.Rel T out τ ∧", "True ∧"),
            ("(out.reg 2).toNat = v", "(out.reg 1).toNat = v"),
            ("out.mem = s.mem", "True"),
        ], cwd=work)
        check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, "SailDivision64Claims", [
            ('bs[k]?', 'bs[k+1]?'),
            ('(_pc :', '(_fixed : base = 0) (_pc :'),
            ('(_pc :', '(_nonzero : (s.reg 2).toNat ≠ 0) (_pc :'),
            ('(_pc :', '(_small : (s.reg 6).toNat < 2^32) (_pc :'),
            ('base.toNat + 279', 'base.toNat + 278'),
            ('(_stackRoom : (s.reg 4).toNat + 8', '(_stackRoom : (s.reg 4).toNat + 7'),
            ('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
            ('k < 279+14', 'k < 279'),
            ('T.can (·.x)', 'T.can (·.r)'),
            ('(a-base).toNat < 279', '(a-base).toNat < 278'),
            ('SailX86.Has σ s.mem a)', 'True)'),
            ('→ T.can (·.r) a)', '→ T.can (·.x) a)'),
            ('Observer.standard', '[]'),
            ('e.isStore = false', 'True'),
            ('e.addr.toNat+e.size ≤', 'e.addr.toNat ≤'),
            ('SailX86.Rel T out τ ∧', 'True ∧'),
            ('((s.reg 7).toNat % 256)', '((s.reg 7).toNat % 128)'),
            ('RuntimeDivision.divide 64', 'RuntimeDivision.divide 32'),
            ('(2^63)', '(2^62)'),
            ('(s.reg 6).toNat', '(s.reg 7).toNat'),
            ('(s.reg 2).toNat', '(s.reg 1).toNat'),
            ('(s.reg 6).toNat', '((s.reg 6).toNat % 2^32)'),
            ('(s.reg 2).toNat', '((s.reg 2).toNat % 2^32)'),
            ('| none => out.reg 0 = 0', '| none => True'),
            ('| some v => out.reg 0 = 1', '| some v => out.reg 0 = 0'),
            ('(out.reg 2).toNat = v', '(out.reg 1).toNat = v'),
            ('s.mem.word (s.reg 4) 8 0', 's.mem.word (s.reg 4) 4 0'),
            ('out.reg 4 = s.reg 4+8', 'out.reg 4 = s.reg 4+16'),
            ('out.mem = s.mem', 'True'),
            ('[0,1,2,4,7,8,9,11,16,17,18,19]', '[0,1,2,4,6,7,8,9,11,16,17,18,19]'),
        ], cwd=work)
        check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, "SailDivision64HostedClaims", [
            ('bs[k]?', 'bs[k+1]?'),
            ('(_pc :', '(_fixed : base = 0) (_pc :'),
            ('(_pc :', '(_nonzero : (s.reg 2).toNat ≠ 0) (_pc :'),
            ('base.toNat + 279 + 14', 'base.toNat + 279'),
            ('≤ 2^21)', '≤ 2^22)'),
            ('(_stackRoom : (s.reg 4).toNat + 8', '(_stackRoom : (s.reg 4).toNat + 7'),
            ('≤ 2^22)', '≤ 2^23)'),
            ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
            ('< 2^16)', '< 2^17)'),
            ('SailX86.Rel T s σ ∧', 'True ∧'),
            ('k < 279+14', 'k < 279'),
            ('Observer.standard', '[]'),
            ('SailX86.Rel T out τ ∧', 'True ∧'),
            ('(out.reg 2).toNat = v', '(out.reg 1).toNat = v'),
            ('out.mem = s.mem', 'True'),
        ], cwd=work)
        check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, "SailComparisonClaims", [
            ('bs[k]?', 'bs[k+1]?'),
            ('(_pc :', '(_fixed : base = 0) (_pc :'),
            ('(_pc :', '(_validOp : 70 ≤ (s.reg 7).toNat % 256 ∧ (s.reg 7).toNat % 256 < 80) (_pc :'),
            ('(_pc :', '(_sign : (s.reg 1).toNat = 2^31) (_pc :'),
            ('(_pc :', '(_small : (s.reg 6).toNat < 2^32) (_pc :'),
            ('(_pc : s.rip = base)', '(_pc : s.rip = base+1)'),
            ('base.toNat + 296', 'base.toNat + 295'),
            ('(_stackRoom : (s.reg 4).toNat + 8', '(_stackRoom : (s.reg 4).toNat + 7'),
            ('((s.reg 7).toNat % 256)', '((s.reg 7).toNat % 128)'),
            ('(s.reg 6).toNat', '(s.reg 7).toNat'),
            ('(s.reg 2).toNat', '(s.reg 1).toNat'),
            ('(s.reg 1).toNat', '(s.reg 3).toNat'),
            ('(s.reg 6).toNat', '((s.reg 6).toNat % 2^32)'),
            ('(s.reg 2).toNat', '((s.reg 2).toNat % 2^32)'),
            ('(s.reg 1).toNat', '((s.reg 1).toNat % 2^32)'),
            ('(out.reg 0).toNat =', '(out.reg 2).toNat ='),
            ('(out.reg 0).toNat =', '0 ='),
            ('s.mem.word (s.reg 4) 8 0', 's.mem.word (s.reg 4) 4 0'),
            ('out.reg 4 = s.reg 4+8', 'out.reg 4 = s.reg 4+16'),
            ('out.mem = s.mem', 'True'),
            ('[0,1,4,6,8,9,16,17,18,19]', '[0,1,2,4,6,8,9,16,17,18,19]'),
            ('[0,1,4,6,8,9,16,17,18,19]', '[0,1,4,6,7,8,9,16,17,18,19]'),
            ('Observer.standard', '[]'),
            ('e.isStore = false', 'True'),
            ('(s.reg 4).toNat ≤ e.addr.toNat', 'True'),
            ('e.addr.toNat+e.size ≤', 'e.addr.toNat ≤'),
            ('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
            ('k < 296+14', 'k < 296'),
            ('T.can (·.x)', 'T.can (·.r)'),
            ('(a-base).toNat < 296', '(a-base).toNat < 295'),
            ('SailX86.Has σ s.mem a)', 'True)'),
            ('→ T.can (·.r) a)', '→ T.can (·.x) a)'),
            ('SailX86.Rel T out τ ∧', 'True ∧'),
        ], cwd=work)
        check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, "SailComparisonHostedClaims", [
            ('bs[k]?', 'bs[k+1]?'),
            ('(_pc :', '(_fixed : base = 0) (_pc :'),
            ('(_pc :', '(_sign : (s.reg 1).toNat = 2^31) (_pc :'),
            ('base.toNat + 296 + 14', 'base.toNat + 296'),
            ('≤ 2^21)', '≤ 2^22)'),
            ('(_stackRoom : (s.reg 4).toNat + 8', '(_stackRoom : (s.reg 4).toNat + 7'),
            ('≤ 2^22)', '≤ 2^23)'),
            ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
            ('< 2^16)', '< 2^17)'),
            ('SailX86.Rel T s σ ∧', 'True ∧'),
            ('k < 296+14', 'k < 296'),
            ('Observer.standard', '[]'),
            ('SailX86.Rel T out τ ∧', 'True ∧'),
            ('(out.reg 0).toNat =', '(out.reg 2).toNat ='),
            ('out.mem = s.mem', 'True'),
        ], cwd=work)
        check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, "SailRelocateClaims", [
            ('(_valid :', '(_fixed : base = 0) (_valid :'),
            ('24 * rows.length', '16 * rows.length'),
            ('rows a.toNat', 'rows.reverse a.toNat'),
            ('out.mem a = s.mem a', 'True'),
            ('[2,4,5,8,9,10,11,12,13,14,15]', '[2,4,5,8,9,10,11,12,13,14]'),
            ('out.reg 6 = BitVec.ofNat 64 (base+Relocate.stop)', 'out.reg 6 = BitVec.ofNat 64 Relocate.stop'),
            ('+ 55 :=', '+ 50 :='),
            ('e.addr.toNat + e.size ≤ base+hi', 'e.addr.toNat ≤ base+hi'),
            ('Observer.standard', '[]'),
            ('(_ordered : lo ≤ hi)', '(_ordered : lo < hi)'),
            ('e.isStore = false →', 'e.isStore = true →'),
            ('e.size = 0 ∨', 'True ∨'),
            ('.toNat+Relocate.first ≤ e.addr.toNat', '.toNat+Relocate.stop ≤ e.addr.toNat'),
            ('e.addr.toNat+e.size ≤', 'e.addr.toNat ≤'),
            ('.toNat+Relocate.stop)))', '.toNat+Relocate.stop+8)))'),
            ('SailX86.Rel T out τ ∧', 'True ∧'),
            ('(_fits : base+hi ≤ 2^64)', '(_fits : base+hi < 2^64)'),
            ('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
            ('k < 55+14', 'k < 55'),
            ('T.can (·.x)', 'T.can (·.r)'),
            ('.toNat < 55 →', '.toNat < 54 →'),
            ('SailX86.Has σ s.mem a)', 'True)'),
            ('→ T.can (·.r) a)', '→ T.can (·.x) a)'),
            ('→ T.can (·.w) a)', '→ T.can (·.r) a)'),
            ('base+Relocate.first ≤ a.toNat', 'base+Relocate.first+8 ≤ a.toNat'),
            ('a.toNat < base+Relocate.stop', 'a.toNat < base+Relocate.stop-8'),
            ('base+lo ≤ a.toNat', 'base+lo+8 ≤ a.toNat'),
            ('a.toNat < base+hi', 'a.toNat < base+hi-8'),
        ], cwd=work)
        check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, "SailRelocateHostedClaims", [
            ('(_valid :', '(_fixed : base = 0) (_valid :'),
            ('24 * rows.length', '16 * rows.length'),
            ('rows a.toNat', 'rows.reverse a.toNat'),
            ('out.mem a = s.mem a', 'True'),
            ('[2,4,5,8,9,10,11,12,13,14,15]', '[2,4,5,8,9,10,11,12,13,14]'),
            ('out.reg 6 = BitVec.ofNat 64 (base+Relocate.stop)', 'out.reg 6 = BitVec.ofNat 64 Relocate.stop'),
            ('+ 55 :=', '+ 50 :='),
            ('e.addr.toNat + e.size ≤ base+hi', 'e.addr.toNat ≤ base+hi'),
            ('Observer.standard', '[]'),
            ('(_ordered : lo ≤ hi)', '(_ordered : lo < hi)'),
            ('e.isStore = false →', 'e.isStore = true →'),
            ('e.size = 0 ∨', 'True ∨'),
            ('.toNat+Relocate.first ≤ e.addr.toNat', '.toNat+Relocate.stop ≤ e.addr.toNat'),
            ('e.addr.toNat+e.size ≤', 'e.addr.toNat ≤'),
            ('.toNat+Relocate.stop)))', '.toNat+Relocate.stop+8)))'),
            ('SailX86.Rel T out τ ∧', 'True ∧'),
            ('+ 55 + 14 ≤', '+ 55 ≤'),
            ('+ 55 + 14 ≤ 2^21', '+ 55 + 14 ≤ 2^22'),
            ('(_writableStart : 2^21 ≤ base+lo)', '(_writableStart : 2^20 ≤ base+lo)'),
            ('(_dataRoom : base+hi ≤ 2^22)', '(_dataRoom : base+hi ≤ 2^23)'),
            ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
            ('< 2^16)', '< 2^17)'),
            ('SailX86.Rel T s σ ∧', 'True ∧'),
            ('k < 55+14', 'k < 55'),
            ('T.can (·.x)', 'T.can (·.r)'),
        ], cwd=work)
        check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, "SailArgumentsClaims", [
            ('(_params :', '(_same : ts.length = xs.length) (_params :'),
            ('(_pc :', '(_fixed : base = 0) (_pc :'),
            ('out.mem = s.mem', 'True'),
            ('s.mem.word (s.reg 4) 8 0', 's.mem.word (s.reg 4) 4 0'),
            ('s.reg 4 + 8', 's.reg 4 + 16'),
            ('e.isStore = false', 'True'),
            ('Observer.standard', '[]'),
            ('RuntimeArguments.accepts (ts.map BitVec.toNat)', 'RuntimeArguments.accepts []'),
            ('bytesAt s.mem (s.reg 7) ts', 'bytesAt s.mem (s.reg 6) ts'),
            ('wordsAt s.mem (s.reg 2) xs', 'wordsAt s.mem (s.reg 3) xs'),
            ('s.reg 6 = BitVec.ofNat 64 ts.length', 's.reg 7 = BitVec.ofNat 64 ts.length'),
            ('s.reg 1 = BitVec.ofNat 64 xs.length', 's.reg 2 = BitVec.ofNat 64 xs.length'),
            ('e.addr = s.reg 4 ∧ e.size = 8', 'e.addr = s.reg 4+8 ∧ e.size = 8'),
            ('∧ e.size = 1)', '∧ e.size = 2)'),
            ('BitVec.ofNat 64 (8*j) ∧ e.size = 8', 'BitVec.ofNat 64 (8*j) ∧ e.size = 4'),
            ('∃ j < ts.length', '∃ j ≤ ts.length'),
            ('∃ j < xs.length', '∃ j ≤ xs.length'),
            ('BitVec.ofNat 64 (8*j)', 'BitVec.ofNat 64 (4*j)'),
            ('e.size = 0 ∨', 'True ∨'),
            ('[3,5,6,7,12,13,14,15]', '[3,5,6,7,12,13,14]'),
            ('ts.length < 2^64', 'ts.length ≤ 2^64'),
            ('xs.length < 2^64', 'xs.length ≤ 2^64'),
            ('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
            ('k < 93+14', 'k < 93'),
            ('T.can (·.x)', 'T.can (·.r)'),
            ('(a-base).toNat < 93', '(a-base).toNat < 92'),
            ('SailX86.Has σ s.mem a)', 'True)'),
            ('(_stack : ∀ j < 8', '(_stack : ∀ j < 7'),
            ('(_parameterPages : ∀ j < ts.length', '(_parameterPages : ∀ j < ts.length-1'),
            ('(_argumentPages : ∀ j < 8*xs.length', '(_argumentPages : ∀ j < 4*xs.length'),
            ('SailX86.Rel T out τ ∧', 'True ∧'),
        ], cwd=work)
        check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, "SailArgumentsHostedClaims", [
            ('(_params :', '(_same : ts.length = xs.length) (_params :'),
            ('(_pc :', '(_fixed : base = 0) (_pc :'),
            ('out.mem = s.mem', 'True'),
            ('s.mem.word (s.reg 4) 8 0', 's.mem.word (s.reg 4) 4 0'),
            ('s.reg 4 + 8', 's.reg 4 + 16'),
            ('e.isStore = false', 'True'),
            ('Observer.standard', '[]'),
            ('RuntimeArguments.accepts (ts.map BitVec.toNat)', 'RuntimeArguments.accepts []'),
            ('bytesAt s.mem (s.reg 7) ts', 'bytesAt s.mem (s.reg 6) ts'),
            ('wordsAt s.mem (s.reg 2) xs', 'wordsAt s.mem (s.reg 3) xs'),
            ('s.reg 6 = BitVec.ofNat 64 ts.length', 's.reg 7 = BitVec.ofNat 64 ts.length'),
            ('s.reg 1 = BitVec.ofNat 64 xs.length', 's.reg 2 = BitVec.ofNat 64 xs.length'),
            ('e.addr = s.reg 4 ∧ e.size = 8', 'e.addr = s.reg 4+8 ∧ e.size = 8'),
            ('∧ e.size = 1)', '∧ e.size = 2)'),
            ('BitVec.ofNat 64 (8*j) ∧ e.size = 8', 'BitVec.ofNat 64 (8*j) ∧ e.size = 4'),
            ('∃ j < ts.length', '∃ j ≤ ts.length'),
            ('∃ j < xs.length', '∃ j ≤ xs.length'),
            ('BitVec.ofNat 64 (8*j)', 'BitVec.ofNat 64 (4*j)'),
            ('e.size = 0 ∨', 'True ∨'),
            ('[3,5,6,7,12,13,14,15]', '[3,5,6,7,12,13,14]'),
            ('base.toNat + 93 + 14', 'base.toNat + 93'),
            ('≤ 2^21)', '≤ 2^22)'),
            ('(_stackRoom : (s.reg 4).toNat + 8', '(_stackRoom : (s.reg 4).toNat + 7'),
            ('(_parameterRoom : (s.reg 7).toNat + ts.length ≤ 2^22)', '(_parameterRoom : (s.reg 7).toNat + ts.length ≤ 2^23)'),
            ('(_argumentRoom : (s.reg 2).toNat + 8*xs.length', '(_argumentRoom : (s.reg 2).toNat + 4*xs.length'),
            ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
            ('< 2^16)', '< 2^17)'),
            ('SailX86.Rel T s σ ∧', 'True ∧'),
            ('k < 93+14', 'k < 93'),
            ('T.can (·.x)', 'T.can (·.r)'),
            ('SailX86.Rel T out τ ∧', 'True ∧'),
        ], cwd=work)
        check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, 'SailResolutionClaims', [
            ('(_pc :', '(_fixed : base = 0) (_pc :'),
            ('(_data :', '(_importsOnly : (s.reg 5).toNat < xs.length) (_data :'),
            ('out.rip = base+65', 'out.rip = base+64'),
            ('out.mem = s.mem', 'True'),
            ('((out.reg 7).toNat, (out.reg 1).toNat)', '((out.reg 1).toNat, (out.reg 7).toNat)'),
            ('(s.reg 13).toNat', '(s.reg 12).toNat'),
            ('(xs.map fun p => (p.1.toNat,p.2.toNat))', '(xs.map fun p => (p.2.toNat,p.1.toNat))'),
            ('(s.reg 5).toNat', '(s.reg 6).toNat'),
            ('[0,1,2,6,7,11,16,17,18,19]', '[0,1,2,4,6,7,11,16,17,18,19]'),
            ('Observer.standard', '[]'),
            ('e.isStore = false', 'True'),
            ('e.size = 0 ∨', 'True ∨'),
            ('e.size = 8 ∧', 'e.size = 4 ∧'),
            ('e.addr ∈', 'e.rip ∈'),
            ('s.reg 4+16,', 's.reg 4+24,'),
            ('s.reg 4+112,', 's.reg 4+104,'),
            ('position s+120', 'position s+128'),
            ('position s+136', 'position s+144'),
            ('(s.reg 5 <<< 1)*8+table s,', '(s.reg 5 <<< 1)*4+table s,'),
            ('(s.reg 5 <<< 1)*8+table s+8', '(s.reg 5 <<< 1)*8+table s+4'),
            ('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
            ('k < 65+14', 'k < 65'),
            ('T.can (·.x)', 'T.can (·.r)'),
            ('(a-base).toNat < 65', '(a-base).toNat < 64'),
            ('SailX86.Has σ s.mem a)', 'True)'),
            ('∀ j < 8', '∀ j < 7'),
            ('(_reads : ∀ a ∈ addresses s', '(_reads : ∀ a ∈ (addresses s).take 4'),
            ('SailX86.Rel T out τ ∧', 'True ∧'),
        ], cwd=work)
        check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, 'SailResolutionHostedClaims', [
            ('(_pc :', '(_fixed : base = 0) (_pc :'),
            ('(_data :', '(_importsOnly : (s.reg 5).toNat < xs.length) (_data :'),
            ('out.rip = base+65', 'out.rip = base+64'),
            ('out.mem = s.mem', 'True'),
            ('((out.reg 7).toNat, (out.reg 1).toNat)', '((out.reg 1).toNat, (out.reg 7).toNat)'),
            ('(s.reg 13).toNat', '(s.reg 12).toNat'),
            ('(xs.map fun p => (p.1.toNat,p.2.toNat))', '(xs.map fun p => (p.2.toNat,p.1.toNat))'),
            ('(s.reg 5).toNat', '(s.reg 6).toNat'),
            ('[0,1,2,6,7,11,16,17,18,19]', '[0,1,2,4,6,7,11,16,17,18,19]'),
            ('Observer.standard', '[]'),
            ('e.isStore = false', 'True'),
            ('e.size = 0 ∨', 'True ∨'),
            ('e.size = 8 ∧', 'e.size = 4 ∧'),
            ('e.addr ∈', 'e.rip ∈'),
            ('s.reg 4+16,', 's.reg 4+24,'),
            ('s.reg 4+112,', 's.reg 4+104,'),
            ('position s+120', 'position s+128'),
            ('position s+136', 'position s+144'),
            ('(s.reg 5 <<< 1)*8+table s,', '(s.reg 5 <<< 1)*4+table s,'),
            ('(s.reg 5 <<< 1)*8+table s+8', '(s.reg 5 <<< 1)*8+table s+4'),
            ('base.toNat + 65 + 14', 'base.toNat + 65'),
            ('≤ 2^21)', '≤ 2^22)'),
            ('a.toNat+8 ≤ 2^22', 'a.toNat+7 ≤ 2^22'),
            ('(_readRoom : ∀ a ∈ addresses s', '(_readRoom : ∀ a ∈ (addresses s).take 4'),
            ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
            ('< 2^16)', '< 2^17)'),
            ('SailX86.Rel T s σ ∧', 'True ∧'),
            ('k < 65+14', 'k < 65'),
            ('T.can (·.x)', 'T.can (·.r)'),
            ('SailX86.Rel T out τ ∧', 'True ∧'),
        ], cwd=work)
        check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, 'SailGlobalClaims', [
            ('(_pc :', '(_fixed : base = 0) (_pc :'),
            ('(_data :', '(_validRef : (s.reg 5).toNat < rs.length) (_data :'),
            ('base+71', 'base+70'),
            ('base+233', 'base+232'),
            ('out.mem = s.mem', 'True'),
            ('(out.reg 13).toNat', '(out.reg 12).toNat'),
            ('(s.reg 13).toNat', '(s.reg 12).toNat'),
            ('(rs.map fun g => (g.1.toNat,g.2))', '(rs.map fun g => (0,g.2))'),
            ('(vs.map BitVec.toNat)', '([] : List Nat)'),
            ('(s.reg 5).toNat', '(s.reg 6).toNat'),
            ('[0,1,2,5,6,7,11,13,16,17,18,19]', '[0,1,2,4,5,6,7,11,13,16,17,18,19]'),
            ('Observer.standard', '[]'),
            ('e.isStore = false', 'True'),
            ('e.size = 0 ∨', 'True ∨'),
            ('e.size = 8 ∧', 'e.size = 4 ∧'),
            ('e.addr ∈', 'e.rip ∈'),
            ('s.reg 4+16,', 's.reg 4+24,'),
            ('s.reg 4+112,', 's.reg 4+104,'),
            ('position s+144', 'position s+152'),
            ('position s+160', 'position s+168'),
            ('s.reg 3+32', 's.reg 3+24'),
            ('s.reg 3+48', 's.reg 3+40'),
            ('(s.reg 5 <<< 1)*8+refs s', '(s.reg 5 <<< 1)*4+refs s'),
            ('selected s*8+values s', 'selected s*4+values s'),
            ('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
            ('k < 71+14', 'k < 71'),
            ('T.can (·.x)', 'T.can (·.r)'),
            ('(a-base).toNat < 71', '(a-base).toNat < 70'),
            ('SailX86.Has σ s.mem a)', 'True)'),
            ('∀ j < 8', '∀ j < 7'),
            ('(_reads : ∀ a ∈ addresses s', '(_reads : ∀ a ∈ (addresses s).take 4'),
            ('SailX86.Rel T out τ ∧', 'True ∧'),
        ], cwd=work)
        check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, 'SailGlobalHostedClaims', [
            ('(_pc :', '(_fixed : base = 0) (_pc :'),
            ('(_data :', '(_validRef : (s.reg 5).toNat < rs.length) (_data :'),
            ('base+71', 'base+70'),
            ('base+233', 'base+232'),
            ('out.mem = s.mem', 'True'),
            ('(out.reg 13).toNat', '(out.reg 12).toNat'),
            ('(s.reg 13).toNat', '(s.reg 12).toNat'),
            ('(rs.map fun g => (g.1.toNat,g.2))', '(rs.map fun g => (0,g.2))'),
            ('(vs.map BitVec.toNat)', '([] : List Nat)'),
            ('(s.reg 5).toNat', '(s.reg 6).toNat'),
            ('[0,1,2,5,6,7,11,13,16,17,18,19]', '[0,1,2,4,5,6,7,11,13,16,17,18,19]'),
            ('Observer.standard', '[]'),
            ('e.isStore = false', 'True'),
            ('e.size = 0 ∨', 'True ∨'),
            ('e.size = 8 ∧', 'e.size = 4 ∧'),
            ('e.addr ∈', 'e.rip ∈'),
            ('s.reg 4+16,', 's.reg 4+24,'),
            ('s.reg 4+112,', 's.reg 4+104,'),
            ('position s+144', 'position s+152'),
            ('position s+160', 'position s+168'),
            ('s.reg 3+32', 's.reg 3+24'),
            ('s.reg 3+48', 's.reg 3+40'),
            ('(s.reg 5 <<< 1)*8+refs s', '(s.reg 5 <<< 1)*4+refs s'),
            ('selected s*8+values s', 'selected s*4+values s'),
            ('base.toNat + 71 + 14', 'base.toNat + 71'),
            ('≤ 2^21)', '≤ 2^22)'),
            ('a.toNat+8 ≤ 2^22', 'a.toNat+7 ≤ 2^22'),
            ('(_readRoom : ∀ a ∈ addresses s', '(_readRoom : ∀ a ∈ (addresses s).take 4'),
            ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
            ('< 2^16)', '< 2^17)'),
            ('SailX86.Rel T s σ ∧', 'True ∧'),
            ('k < 71+14', 'k < 71'),
            ('T.can (·.x)', 'T.can (·.r)'),
            ('SailX86.Rel T out τ ∧', 'True ∧'),
        ], cwd=work)
        check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, "SailByteClaims", [
            ("regF bs h.k == 7#3", "regF bs h.k == 6#3"),
            (".fin + 1", ".fin + 2"),
            (".setWidth 64", ".signExtend 64"),
            ("sI .cmp [.r (reg8 h.rex (h.rm bs h.k).n) 8", "sI .cmp [.r (reg8 h.rex (h.rm bs h.k).n) 32"),
            (".r (reg8 h.rex (reg4 h.r (regF bs h.k))) 8", ".r (reg4 h.r (regF bs h.k)) 8"),
            ("sI .test", "sI .and"),
        ], cwd=work)
        check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, "SailMovupsClaims", [
            ("== 0x10#8", "== 0x11#8"),
            ("== 0x11#8", "== 0x10#8"),
            ("(h.rm bs (h.k + 1)).vop 128])", "(h.rm bs (h.k + 1)).vop 256])"),
            (".v (reg4 h.r (regF bs (h.k + 1))) 128])", ".v (reg4 h.b (regF bs (h.k + 1))) 128])"),
            ("(h.rm bs (h.k + 1)).vop 128,", "(h.rm bs h.k).vop 128,"),
            ("(h.rm bs (h.k + 1)).vop 128])", "(h.rm bs (h.k + 1)).vop 128] 1)"),
        ], cwd=work)
        check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, "SailVmovupsClaims", [
            ("== 0x10#8", "== 0x11#8"),
            ("h.pp == 0#2 && h.op == 0x11#8", "h.pp == 2#2 && h.op == 0x11#8"),
            ("h.op == 0x10#8 && h.v == 0", "h.op == 0x10#8 && h.v == 1"),
            ("(h.rm bs).vop h.vl])", "(h.rm bs).vop 128])"),
            (".v (reg4 h.r (regF bs h.k)) h.vl])", ".v (reg4 h.b (regF bs h.k)) h.vl])"),
            ("(h.rm bs).vop h.vl])", "(h.rm bs).vop h.vl] 1)"),
        ], cwd=work)
        check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, "SailVandpsClaims", [
            ("pp := 0", "pp := 1"),
            ("op := 0x54", "op := 0x55"),
            ("op := 0x54,", "op := 0x54, v := false,"),
            (".v h.v h.vl", ".v 0 h.vl"),
            ("reg4 h.r", "reg4 h.b"),
            ("(h.rm bs).vop h.vl", "(h.rm bs).vop 128"),
        ], cwd=work)
        check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, "SailDiv32Claims", [
            ("== 0xf7#8", "== 0xf6#8"),
            ("!h.w", "h.w"),
            ("(h.rm bs h.k).isReg", "!(h.rm bs h.k).isReg"),
            ("regF bs h.k == 6#3", "regF bs h.k == 4#3"),
            (".r (h.rm bs h.k).n 32", ".r (h.rm bs h.k).n 64"),
            ("h.k + 1", "h.k + 2"),
        ], cwd=work)
        check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, "SailTzcntClaims", [
            ("h.f3 && h.w", "!h.f3 && h.w"),
            ("h.f3 && h.w", "h.f3 && !h.w"),
            ("== 0xbc#8", "== 0xbd#8"),
            ("Executes bs [.bmi]", "Executes bs []"),
            ("reg4 h.r", "reg4 h.b"),
            ("(h.rm bs (h.k + 1)).op 64", "(h.rm bs (h.k + 1)).op 32"),
            (".fin) = true", ".fin + 1) = true"),
        ], cwd=work)
        check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, "SailMovmskpdClaims", [
            ("h.pp == 1#2", "h.pp == 0#2"),
            ("h.op == 0x50#8", "h.op == 0x51#8"),
            ("h.v == 0", "h.v == 1"),
            ("&& (h.rm bs).isReg", "&& !(h.rm bs).isReg"),
            ("reg4 h.r", "reg4 h.b"),
            ("(h.rm bs).vop h.vl", "(h.rm bs).vop 128"),
        ], cwd=work)
        check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, "SailLzcntClaims", [
            ("!h.f2 && h.f3", "!h.f2 && !h.f3"),
            ("== 0xbd#8", "== 0xbc#8"),
            ("Executes bs [.lzcnt]", "Executes bs []"),
            ("reg4 h.r", "reg4 h.b"),
            ("(h.rm bs (h.k + 1)).op h.os", "(h.rm bs (h.k + 1)).op 32"),
            (".fin) = true", ".fin + 1) = true"),
            ("Register.has_lzcnt", "Register.has_bmi1"),
            ("= [.lzcnt] :=", "= [] :="),
        ], cwd=work)
        check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, "SailFloatClaims", [
            ("e < 2048 →", "e ≤ 2048 →"),
            ("(s : Sign) (e m : Nat)", "(s : Sign) (e m : Nat) (_extra : m < 2 ^ 52)"),
            ("F64.signed (minus s)", "F64.signed false"),
            ("e * 2 ^ 52", "e * 2 ^ 51"),
            ("m % 2 ^ 52", "m % 2 ^ 51"),
            ("m % 2 ^ 52", "m"),
        ], cwd=work)
        check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, "SailResizeClaims", [
            ('(_invalid :', '(_fixed : base = 0) (_invalid :'),
            ('2^63 ≤ (s.reg 1).toNat ∨', '2^63 < (s.reg 1).toNat ∨'),
            ('(s.reg 1).toNat ∨ 2^63', '(s.reg 1).toNat ∧ 2^63'),
            ('2^63 ≤ (s.reg 1).toNat*', '2^62 ≤ (s.reg 1).toNat*'),
            ('(s.reg 1).toNat*(s.reg 8).toNat', '((s.reg 1)*(s.reg 8)).toNat'),
            ('(s.reg 8).toNat)', '(s.reg 9).toNat)'),
            ('(_loaded : ∀ k b, bs[k]? = some b → s.mem (base + BitVec.ofNat 64 k) = b)', '(_loaded : True)'),
            ('s.rip = base)', 's.rip = base+1)'),
            ('out.reg 0 = 1', 'out.reg 0 = 0'),
            ('out.reg 2 = 0', 'out.reg 2 = 1'),
            ('out.rip = s.mem.word (s.reg 4) 8 0', 'out.rip = s.mem.word (s.reg 4) 4 0'),
            ('out.reg 4 = s.reg 4+8', 'out.reg 4 = s.reg 4+16'),
            ('out.mem = s.mem', 'True'),
            ('[0,2,4,10,16,17,18,19]', '[0,1,2,4,10,16,17,18,19]'),
            ('[0,2,4,10,16,17,18,19]', '[0,2,4,8,10,16,17,18,19]'),
            ('Observer.standard', '[]'),
            ('e.isStore = false', 'True'),
            ('e.addr.toNat+e.size ≤', 'e.addr.toNat ≤'),
            ('base.toNat + 172 ≤', 'base.toNat + 171 ≤'),
            ('(_stackRoom : (s.reg 4).toNat + 8', '(_stackRoom : (s.reg 4).toNat + 7'),
            ('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
            ('k < 172+14', 'k < 172'),
            ('T.can (·.x)', 'T.can (·.r)'),
            ('(a-base).toNat < 172', '(a-base).toNat < 171'),
            ('SailX86.Has σ s.mem a)', 'True)'),
            ('(fun e => e.size = 0 ∨', '(fun e => True ∨'),
            ('SailX86.Rel T out τ ∧', 'True ∧'),
        ], cwd=work)
        check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, "SailResizeHostedClaims", [
            ('(_invalid :', '(_fixed : base = 0) (_invalid :'),
            ('2^63 ≤ (s.reg 1).toNat ∨', '2^63 < (s.reg 1).toNat ∨'),
            ('(s.reg 1).toNat ∨ 2^63', '(s.reg 1).toNat ∧ 2^63'),
            ('2^63 ≤ (s.reg 1).toNat*', '2^62 ≤ (s.reg 1).toNat*'),
            ('(s.reg 1).toNat*(s.reg 8).toNat', '((s.reg 1)*(s.reg 8)).toNat'),
            ('(s.reg 8).toNat)', '(s.reg 9).toNat)'),
            ('(_loaded : ∀ k b, bs[k]? = some b → s.mem (base + BitVec.ofNat 64 k) = b)', '(_loaded : True)'),
            ('s.rip = base)', 's.rip = base+1)'),
            ('out.reg 0 = 1', 'out.reg 0 = 0'),
            ('out.reg 2 = 0', 'out.reg 2 = 1'),
            ('out.rip = s.mem.word (s.reg 4) 8 0', 'out.rip = s.mem.word (s.reg 4) 4 0'),
            ('out.reg 4 = s.reg 4+8', 'out.reg 4 = s.reg 4+16'),
            ('out.mem = s.mem', 'True'),
            ('[0,2,4,10,16,17,18,19]', '[0,1,2,4,10,16,17,18,19]'),
            ('[0,2,4,10,16,17,18,19]', '[0,2,4,8,10,16,17,18,19]'),
            ('Observer.standard', '[]'),
            ('e.isStore = false', 'True'),
            ('e.addr.toNat+e.size ≤', 'e.addr.toNat ≤'),
            ('base.toNat + 172 + 14', 'base.toNat + 172'),
            ('≤ 2^21)', '≤ 2^22)'),
            ('≤ 2^22)', '≤ 2^23)'),
            ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
            ('< 2^16)', '< 2^17)'),
            ('SailX86.Rel T s σ ∧', 'True ∧'),
            ('k < 172+14', 'k < 172'),
            ('T.can (·.x)', 'T.can (·.r)'),
            ('(fun e => e.size = 0 ∨', '(fun e => True ∨'),
            ('SailX86.Rel T out τ ∧', 'True ∧'),
        ], cwd=work)
        check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, "SailResizeEnterClaims", [
            ('(_empty :', '(_fixedStack : s.reg 4 = 0) (_empty :'),
            ('(_empty : s.reg 2 = 0)', '(_empty : True)'),
            ('(_size : s.reg 8 = 8)', '(_size : s.reg 8 = 16)'),
            ('0 < (s.reg 1).toNat', '0 ≤ (s.reg 1).toNat'),
            ('(s.reg 1).toNat < 2^60', '(s.reg 1).toNat ≤ 2^60'),
            ('(s.reg 1).toNat < 2^60', '(s.reg 1).toNat < 2^61'),
            ('(_loaded : ∀ k b, bs[k]? = some b → s.mem (base + BitVec.ofNat 64 k) = b)', '(_loaded : True)'),
            ('s.rip = base)', 's.rip = base+1)'),
            ('(out.reg 6).toNat = (s.reg 1).toNat*8', '(out.reg 6).toNat = (s.reg 1).toNat*4'),
            ('out.reg 2 = s.reg 9', 'out.reg 2 = s.reg 8'),
            ('out.reg 7 = base-50992', 'out.reg 7 = base-50984'),
            ('out.rip = base-3872', 'out.rip = base-3864'),
            ('out.reg 4 = s.reg 4 ∧', 'out.reg 4 = s.reg 4+8 ∧'),
            ('out.mem = s.mem', 'True'),
            ('[0,1,2,6,7,10,16,17,18,19]', '[0,1,2,4,6,7,10,16,17,18,19]'),
            ('[0,1,2,6,7,10,16,17,18,19]', '[0,1,2,6,7,10,14,16,17,18,19]'),
            ('Observer.standard', '[]'),
            ('e.size = 0', 'e.size ≤ 8'),
            ('base.toNat + 172 ≤', 'base.toNat + 171 ≤'),
            ('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
            ('k < 172+14', 'k < 172'),
            ('T.can (·.x)', 'T.can (·.r)'),
            ('(a-base).toNat < 172', '(a-base).toNat < 171'),
            ('SailX86.Has σ s.mem a)', 'True)'),
            ('SailX86.Rel T out τ ∧', 'True ∧'),
        ], cwd=work)
        check_statement(["lake", "env", "lean", "-DwarningAsError=true"], env, "SailResizeEnterHostedClaims", [
            ('(_empty :', '(_fixedStack : s.reg 4 = 0) (_empty :'),
            ('(_empty : s.reg 2 = 0)', '(_empty : True)'),
            ('(_size : s.reg 8 = 8)', '(_size : s.reg 8 = 16)'),
            ('0 < (s.reg 1).toNat', '0 ≤ (s.reg 1).toNat'),
            ('(s.reg 1).toNat < 2^60', '(s.reg 1).toNat ≤ 2^60'),
            ('(s.reg 1).toNat < 2^60', '(s.reg 1).toNat < 2^61'),
            ('(_loaded : ∀ k b, bs[k]? = some b → s.mem (base + BitVec.ofNat 64 k) = b)', '(_loaded : True)'),
            ('s.rip = base)', 's.rip = base+1)'),
            ('(out.reg 6).toNat = (s.reg 1).toNat*8', '(out.reg 6).toNat = (s.reg 1).toNat*4'),
            ('out.reg 2 = s.reg 9', 'out.reg 2 = s.reg 8'),
            ('out.reg 7 = base-50992', 'out.reg 7 = base-50984'),
            ('out.rip = base-3872', 'out.rip = base-3864'),
            ('out.reg 4 = s.reg 4 ∧', 'out.reg 4 = s.reg 4+8 ∧'),
            ('out.mem = s.mem', 'True'),
            ('[0,1,2,6,7,10,16,17,18,19]', '[0,1,2,4,6,7,10,16,17,18,19]'),
            ('[0,1,2,6,7,10,16,17,18,19]', '[0,1,2,6,7,10,14,16,17,18,19]'),
            ('Observer.standard', '[]'),
            ('e.size = 0', 'e.size ≤ 8'),
            ('base.toNat + 172 + 14', 'base.toNat + 172'),
            ('≤ 2^21)', '≤ 2^22)'),
            ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
            ('< 2^16)', '< 2^17)'),
            ('SailX86.Rel T s σ ∧', 'True ∧'),
            ('k < 172+14', 'k < 172'),
            ('T.can (·.x)', 'T.can (·.r)'),
            ('SailX86.Rel T out τ ∧', 'True ∧'),
        ], cwd=work)
    if args.exporter:
        export = work / "sail-claims.ndjson"
        with export.open("wb") as stream:
            subprocess.run(["lake", "env", args.exporter.resolve(), "SailX86.Closing", "SailX86.Encodings", *runtime_modules, "--", *claims],
                           cwd=work, env=env, stdout=stream, check=True)
        check_exported(export, claims)
        subprocess.run(["con-leche", "--verified", "--jobs=2", export], check=True)
    if args.replay:
        modules = [f"{folder}.{p.stem}" for folder in ("Compose", "SailX86")
                   for p in sorted((work / folder).glob("*.lean"))]
        modules += list(runtime)

        def replay(module):
            subprocess.run(["lake", "env", "leanchecker", module], cwd=work, env=env, check=True)
            print(f"Replayed {module}", flush=True)

        with ThreadPoolExecutor(max_workers=2) as pool:
            list(pool.map(replay, modules))
        kinds = "Compose, SailX86 and runtime" if runtime else "Compose and SailX86"
        print(f"Replayed all {len(modules)} {kinds} modules", flush=True)


def check_clone_zero_statements(env, work):
    lean = ["lake", "env", "lean", "-DwarningAsError=true"]
    common = clone_zero_statement_mutations() + [('∀ i < 1169+14,', '∀ i < 1169,'),
 ('T.can (·.x)', 'T.can (·.r)'),
 ('(s.mem.bytes base 1169)', '(s.mem.bytes base 1168)'),
 ('base s.mem footprint', 'base s.mem (fun _ => True)'),
 ('SailX86.Rel T expected τ', 'True')]
    check_statement(lean, env, "SailCloneZeroClaims", common + clone_reserve_code_mutations() + [('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
 ('(a-base).toNat < 1169', '(a-base).toNat < 1168'),
 ('SailX86.Has σ s.mem a)', 'True)'),
 ('(_readable : ∀ a ∈ readAddresses, ∀ j < 8,', '(_readable : ∀ a ∈ readAddresses, ∀ j < 7,'),
 ('(_writable : ∀ a ∈ stores, ∀ j < 8,', '(_writable : ∀ a ∈ stores, ∀ j < 7,'),
 ('T.can (·.w)', 'T.can (·.r)')], cwd=work)
    check_statement(lean, env, "SailCloneZeroHostedClaims", common + [('base.toNat+1169+14', 'base.toNat+1169'),
 ('≤ 2^21)', '≤ 2^22)'),
 ('(s.reg 7).toNat+24 ≤ 2^22', '(s.reg 7).toNat+16 ≤ 2^22'),
 ('2^21+160 ≤', '2^21+152 ≤'),
 ('(s.reg 4).toNat+8 ≤ 2^22', '(s.reg 4).toNat ≤ 2^22'),
 ('(s.reg 15).toNat ≤ (s.reg 4).toNat-152', '(s.reg 15).toNat ≤ (s.reg 4).toNat-144'),
 ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
 ('(s.reg l).toNat < 2)', '(s.reg l).toNat < 3)'),
 ('< 2^16)', '< 2^17)'),
 ('SailX86.Rel T s σ ∧', 'True ∧')], cwd=work)


def check_clone_within_statements(env, work):
    lean = ["lake", "env", "lean", "-DwarningAsError=true"]
    common = clone_within_statement_mutations() + [('∀ i < 1169+14,', '∀ i < 1169,'),
 ('T.can (·.x)', 'T.can (·.r)'),
 ('(s.mem.bytes base 1169)', '(s.mem.bytes base 1168)'),
 ('base s.mem footprint', 'base s.mem (fun _ => True)'),
 ('SailX86.Rel T out τ ∧', 'True ∧')]
    check_statement(lean, env, "SailCloneWithinClaims", common + clone_within_code_mutations() + [('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
 ('(a-base).toNat < 1169', '(a-base).toNat < 1168'),
 ('SailX86.Has σ s.mem a)', 'True)'),
 ('(_readable : ∀ a ∈ readAddresses, ∀ j < 8,', '(_readable : ∀ a ∈ readAddresses, ∀ j < 7,'),
 ('(_writable : ∀ a ∈ stores, ∀ j < 8,', '(_writable : ∀ a ∈ stores, ∀ j < 7,'),
 ('(_copyReads : ∀ j < size,', '(_copyReads : ∀ j < size-1,'),
 ('(_copyWrites : ∀ j < size,', '(_copyWrites : ∀ j < size-1,')], cwd=work)
    check_statement(lean, env, "SailCloneWithinHostedClaims", common + [('base.toNat+1169+14', 'base.toNat+1169'),
 ('≤ 2^21)', '≤ 2^22)'),
 ('(s.reg 7).toNat+24 ≤ 2^22', '(s.reg 7).toNat+16 ≤ 2^22'),
 ('2^21+160 ≤', '2^21+152 ≤'),
 ('(s.reg 4).toNat+8 ≤ 2^22', '(s.reg 4).toNat ≤ 2^22'),
 ('(s.reg 15).toNat ≤ (s.reg 4).toNat-152', '(s.reg 15).toNat ≤ (s.reg 4).toNat-144'),
 ('(s.reg 6).toNat+size ≤ 2^22', '(s.reg 6).toNat+size ≤ 2^23'),
 ('2^21 ≤ dst.toNat', '2^20 ≤ dst.toNat'),
 ('dst.toNat+size ≤ 2^22', 'dst.toNat+size ≤ 2^23'),
 ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
 ('(s.reg l).toNat < 2)', '(s.reg l).toNat < 3)'),
 ('< 2^16)', '< 2^17)'),
 ('SailX86.Rel T s σ ∧', 'True ∧')], cwd=work)


def check_clone_enter_statements(env, work):
    lean = ["lake", "env", "lean", "-DwarningAsError=true"]
    common = clone_enter_statement_mutations() + [('∀ i < 518+14,', '∀ i < 518,'),
 ('T.can (·.x)', 'T.can (·.r)'),
 ('base s.mem footprint', 'base s.mem (fun _ => True)'),
 ('SailX86.Rel T expected τ', 'True')]
    check_statement(lean, env, "SailCloneEnterClaims", common + clone_enter_room_mutations() + [('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
 ('(a-base).toNat < 518', '(a-base).toNat < 517'),
 ('SailX86.Has σ s.mem a)', 'True)'),
 ('(_reads : ∀ a ∈ [s.reg 7,s.reg 7+8,s.reg 7+16],', '(_reads : ∀ a ∈ [s.reg 7,s.reg 7+8],'),
 ('∀ j < 8, T.can (·.r)', '∀ j < 7, T.can (·.r)'),
 ('∀ j < 8, T.can (·.w)', '∀ j < 7, T.can (·.w)'),
 ('T.can (·.w)', 'T.can (·.r)')], cwd=work)
    check_statement(lean, env, "SailCloneEnterHostedClaims", common + [('base.toNat+518+14', 'base.toNat+518'),
 ('≤ 2^21)', '≤ 2^22)'),
 ('(s.reg 7).toNat+24 ≤ 2^22', '(s.reg 7).toNat+16 ≤ 2^22'),
 ('2^21+160 ≤', '2^21+152 ≤'),
 ('(s.reg 4).toNat ≤ 2^22', '(s.reg 4).toNat ≤ 2^23'),
 ('(s.reg 15).toNat ≤ (s.reg 4).toNat-152', '(s.reg 15).toNat ≤ (s.reg 4).toNat-144'),
 ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
 ('(s.reg l).toNat < 2)', '(s.reg l).toNat < 3)'),
 ('< 2^16)', '< 2^17)'),
 ('SailX86.Rel T s σ ∧', 'True ∧')], cwd=work)


def check_copy_loop_statements(env, work):
    lean = ["lake", "env", "lean", "-DwarningAsError=true"]
    common = copy_loop_statement_mutations() + [
        ('∀ i < 518+14,', '∀ i < 518,'),
        ('T.can (·.x)', 'T.can (·.r)'),
        ('SailX86.Rel T out τ ∧', 'True ∧'),
        ('base s.mem footprint', 'base s.mem (fun _ => True)'),
    ]
    check_statement(lean, env, 'SailCopyLoopClaims', common + copy_loop_code_mutations() + [
        ('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
        ('(a-base).toNat < 518', '(a-base).toNat < 517'),
        ('SailX86.Has σ s.mem a)', 'True)'),
        ('(_reads : ∀ j < 64*n,', '(_reads : ∀ j < 64*n-1,'),
        ('(_writes : ∀ j < 64*n,', '(_writes : ∀ j < 64*n-1,'),
        ('T.can (·.w)', 'T.can (·.r)'),
    ], cwd=work)
    check_statement(lean, env, 'SailCopyLoopHostedClaims', common + [
        ('base.toNat+518+14', 'base.toNat+518'),
        ('≤ 2^21)', '≤ 2^22)'),
        ('(s.reg 0+s.reg 3).toNat+64*n ≤ 2^22', '(s.reg 0+s.reg 3).toNat+64*n ≤ 2^23'),
        ('(s.reg 0+s.reg 1).toNat+64*n ≤ 2^22', '(s.reg 0+s.reg 1).toNat+64*n ≤ 2^23'),
        ('2^21 ≤ (s.reg 0+s.reg 1).toNat', '2^20 ≤ (s.reg 0+s.reg 1).toNat'),
        ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
        ('(s.reg l).toNat < 2)', '(s.reg l).toNat < 3)'),
        ('< 2^16)', '< 2^17)'),
        ('SailX86.Rel T s σ ∧', 'True ∧'),
    ], cwd=work)


def check_copy_wide_statements(env, work):
    lean = ["lake", "env", "lean", "-DwarningAsError=true"]
    common = copy_wide_statement_mutations() + [('∀ i < 518+14,', '∀ i < 518,'),
 ('T.can (·.x)', 'T.can (·.r)'),
 ('SailX86.Rel T out τ ∧', 'True ∧'),
 ('base s.mem footprint', 'base s.mem (fun _ => True)')]
    check_statement(lean, env, 'SailCopyWideClaims', common + copy_wide_code_mutations() + [('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
 ('(a-base).toNat < 518', '(a-base).toNat < 517'),
 ('SailX86.Has σ s.mem a)', 'True)'),
 ('(_reads : ∀ j < (s.reg 0).toNat,', '(_reads : ∀ j < (s.reg 0).toNat-1,'),
 ('(_writes : ∀ j < (s.reg 0).toNat,', '(_writes : ∀ j < (s.reg 0).toNat-1,'),
 ('T.can (·.w)', 'T.can (·.r)')], cwd=work)
    check_statement(lean, env, 'SailCopyWideHostedClaims', common + [('base.toNat+518+14', 'base.toNat+518'),
 ('≤ 2^21)', '≤ 2^22)'),
 ('(s.reg 3).toNat+(s.reg 0).toNat ≤ 2^22', '(s.reg 3).toNat+(s.reg 0).toNat ≤ 2^23'),
 ('(s.reg 1).toNat+(s.reg 0).toNat ≤ 2^22', '(s.reg 1).toNat+(s.reg 0).toNat ≤ 2^23'),
 ('2^21 ≤ (s.reg 1).toNat', '2^20 ≤ (s.reg 1).toNat'),
 ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
 ('(s.reg l).toNat < 2)', '(s.reg l).toNat < 3)'),
 ('< 2^16)', '< 2^17)'),
 ('SailX86.Rel T s σ ∧', 'True ∧')], cwd=work)


def check_copy_wide_body_statements(env, work):
    lean = ["lake", "env", "lean", "-DwarningAsError=true"]
    check_statement(lean, env, 'SailCopyWideBodyClaims', copy_wide_body_statement_mutations() + [('∀ i < 518+14,', '∀ i < 518,'),
 ('T.can (·.x)', 'T.can (·.r)'),
 ('SailX86.Rel T out τ ∧', 'True ∧'),
 ('base s.mem footprint', 'base s.mem (fun _ => True)'),
 ('(_code : ∀ i < 518,', '(_code : ∀ i < 517,'),
 ('(_code : ∀ i < 518, (s.reg 0).toNat ≤', '(_code : ∀ i < 518, (s.reg 0).toNat-1 ≤'),
 ('(base+BitVec.ofNat 64 i-s.reg 1).toNat)', '(base+BitVec.ofNat 64 i-s.reg 3).toNat)'),
 ('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
 ('(_features : ∀ a, (a-base).toNat < 518', '(_features : ∀ a, (a-base).toNat < 517'),
 ('SailX86.Has σ s.mem a)', 'True)'),
 ('(_reads : ∀ j < (s.reg 0).toNat,', '(_reads : ∀ j < (s.reg 0).toNat-1,'),
 ('(_writes : ∀ j < (s.reg 0).toNat,', '(_writes : ∀ j < (s.reg 0).toNat-1,'),
 ('(_stackReads : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152],',
  '(_stackReads : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144],'),
 ('∀ j < 8, T.can (·.r)', '∀ j < 7, T.can (·.r)'),
 ('T.can (·.w)', 'T.can (·.r)')], cwd=work)
    check_statement(lean, env, 'SailCopyWideBodyHostedClaims', copy_wide_body_statement_mutations() + [('∀ i < 518+14,', '∀ i < 518,'),
 ('T.can (·.x)', 'T.can (·.r)'),
 ('SailX86.Rel T out τ ∧', 'True ∧'),
 ('base s.mem footprint', 'base s.mem (fun _ => True)'),
 ('base.toNat+518+14', 'base.toNat+518'),
 ('≤ 2^21)', '≤ 2^22)'),
 ('(s.reg 3).toNat+(s.reg 0).toNat ≤ 2^22', '(s.reg 3).toNat+(s.reg 0).toNat ≤ 2^23'),
 ('(_stackRoom : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152],',
  '(_stackRoom : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144],'),
 ('(s.reg 1).toNat+(s.reg 0).toNat ≤ 2^22', '(s.reg 1).toNat+(s.reg 0).toNat ≤ 2^23'),
 ('2^21 ≤ (s.reg 1).toNat', '2^20 ≤ (s.reg 1).toNat'),
 ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
 ('(s.reg l).toNat < 2)', '(s.reg l).toNat < 3)'),
 ('< 2^16)', '< 2^17)'),
 ('SailX86.Rel T s σ ∧', 'True ∧')], cwd=work)


def check_clone_wide_statements(env, work):
    lean = ["lake", "env", "lean", "-DwarningAsError=true"]
    check_statement(lean, env, 'SailCloneWideClaims', clone_wide_statement_mutations() + [('∀ i < 1169+14,', '∀ i < 1169,'),
 ('T.can (·.x)', 'T.can (·.r)'),
 ('(s.mem.bytes base 1169)', '(s.mem.bytes base 1168)'),
 ('base s.mem footprint', 'base s.mem (fun _ => True)'),
 ('SailX86.Rel T out τ ∧', 'True ∧'),
 ('(_stack : 160 ≤', '(_stack : 152 ≤'),
 ('(s.reg 4).toNat < 2^63', '(s.reg 4).toNat < 2^64'),
 ('(s.reg 15).toNat ≤ (s.reg 4).toNat-152', '(s.reg 15).toNat ≤ (s.reg 4).toNat-144'),
 ('∀ i < 518, 8 ≤', '∀ i < 517, 8 ≤'),
 ('∀ i < 518, 8 ≤', '∀ i < 518, 7 ≤'),
 ('∀ i < 177, 8 ≤', '∀ i < 176, 8 ≤'),
 ('∀ i < 177, 8 ≤', '∀ i < 177, 7 ≤'),
 ('(_copyCode : ∀ i < 518,', '(_copyCode : ∀ i < 517,'),
 ('size ≤ (base+BitVec.ofNat 64 i-dst)', 'size-1 ≤ (base+BitVec.ofNat 64 i-dst)'),
 ('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
 ('(a-base).toNat < 1169', '(a-base).toNat < 1168'),
 ('SailX86.Has σ s.mem a)', 'True)'),
 ('(_readable : ∀ a ∈ readAddresses, ∀ j < 8,', '(_readable : ∀ a ∈ readAddresses, ∀ j < 7,'),
 ('(_writable : ∀ a ∈ stores, ∀ j < 8,', '(_writable : ∀ a ∈ stores, ∀ j < 7,'),
 ('(_copyReads : ∀ j < size,', '(_copyReads : ∀ j < size-1,'),
 ('(_copyWrites : ∀ j < size,', '(_copyWrites : ∀ j < size-1,'),
 ('(_fits : (s.reg 2).toNat < 2^61)', '(_fits : (s.reg 2).toNat ≤ 2^61)')], cwd=work)
    check_statement(lean, env, 'SailCloneWideHostedClaims', clone_wide_statement_mutations() + [('∀ i < 1169+14,', '∀ i < 1169,'),
 ('T.can (·.x)', 'T.can (·.r)'),
 ('(s.mem.bytes base 1169)', '(s.mem.bytes base 1168)'),
 ('base s.mem footprint', 'base s.mem (fun _ => True)'),
 ('SailX86.Rel T out τ ∧', 'True ∧'),
 ('base.toNat+1169+14', 'base.toNat+1169'),
 ('≤ 2^21)', '≤ 2^22)'),
 ('(s.reg 7).toNat+24 ≤ 2^22', '(s.reg 7).toNat+16 ≤ 2^22'),
 ('2^21+160 ≤', '2^21+152 ≤'),
 ('(s.reg 4).toNat+8 ≤ 2^22', '(s.reg 4).toNat ≤ 2^22'),
 ('(s.reg 15).toNat ≤ (s.reg 4).toNat-152', '(s.reg 15).toNat ≤ (s.reg 4).toNat-144'),
 ('(s.reg 6).toNat+size ≤ 2^22', '(s.reg 6).toNat+size ≤ 2^23'),
 ('2^21 ≤ dst.toNat', '2^20 ≤ dst.toNat'),
 ('dst.toNat+size ≤ 2^22', 'dst.toNat+size ≤ 2^23'),
 ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
 ('(s.reg l).toNat < 2)', '(s.reg l).toNat < 3)'),
 ('< 2^16)', '< 2^17)'),
 ('SailX86.Rel T s σ ∧', 'True ∧'),
 ('(_large :', '(_fits : (s.reg 2).toNat < 2^61) (_large :')], cwd=work)


def check_clone_capacity_statements(env, work):
    lean = ["lake", "env", "lean", "-DwarningAsError=true"]
    check_statement(lean, env, 'SailCloneCapacityClaims', clone_capacity_statement_mutations() + [('∀ i < 1169+14,', '∀ i < 1169,'),
 ('T.can (·.x)', 'T.can (·.r)'),
 ('(s.mem.bytes base 1169)', '(s.mem.bytes base 1168)'),
 ('base s.mem footprint', 'base s.mem (fun _ => True)'),
 ('SailX86.Rel T out τ ∧', 'True ∧'),
 ('(_stack : 160 ≤', '(_stack : 152 ≤'),
 ('(s.reg 4).toNat < 2^63', '(s.reg 4).toNat < 2^64'),
 ('(s.reg 15).toNat ≤ (s.reg 4).toNat-152', '(s.reg 15).toNat ≤ (s.reg 4).toNat-144'),
 ('∀ i < 518, 8 ≤', '∀ i < 517, 8 ≤'),
 ('∀ i < 518, 8 ≤', '∀ i < 518, 7 ≤'),
 ('∀ i < 177, 8 ≤', '∀ i < 176, 8 ≤'),
 ('∀ i < 177, 8 ≤', '∀ i < 177, 7 ≤'),
 ('(_copyCode : ∀ i < 518,', '(_copyCode : ∀ i < 517,'),
 ('size ≤ (base+BitVec.ofNat 64 i-dst)', 'size-1 ≤ (base+BitVec.ofNat 64 i-dst)'),
 ('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
 ('(a-base).toNat < 1169', '(a-base).toNat < 1168'),
 ('SailX86.Has σ s.mem a)', 'True)'),
 ('(_readable : ∀ a ∈ readAddresses, ∀ j < 8,', '(_readable : ∀ a ∈ readAddresses, ∀ j < 7,'),
 ('(_writable : ∀ a ∈ stores, ∀ j < 8,', '(_writable : ∀ a ∈ stores, ∀ j < 7,'),
 ('(_copyReads : ∀ j < size,', '(_copyReads : ∀ j < size-1,'),
 ('(_copyWrites : ∀ j < size,', '(_copyWrites : ∀ j < size-1,'),
 ('(_fits : (s.reg 2).toNat < 2^61)', '(_fits : (s.reg 2).toNat ≤ 2^61)')], cwd=work)
    check_statement(lean, env, 'SailCloneCapacityHostedClaims', clone_capacity_statement_mutations() + [('∀ i < 1169+14,', '∀ i < 1169,'),
 ('T.can (·.x)', 'T.can (·.r)'),
 ('(s.mem.bytes base 1169)', '(s.mem.bytes base 1168)'),
 ('base s.mem footprint', 'base s.mem (fun _ => True)'),
 ('SailX86.Rel T out τ ∧', 'True ∧'),
 ('base.toNat+1169+14', 'base.toNat+1169'),
 ('≤ 2^21)', '≤ 2^22)'),
 ('(s.reg 7).toNat+24 ≤ 2^22', '(s.reg 7).toNat+16 ≤ 2^22'),
 ('2^21+160 ≤', '2^21+152 ≤'),
 ('(s.reg 4).toNat+8 ≤ 2^22', '(s.reg 4).toNat ≤ 2^22'),
 ('(s.reg 15).toNat ≤ (s.reg 4).toNat-152', '(s.reg 15).toNat ≤ (s.reg 4).toNat-144'),
 ('(s.reg 6).toNat+size ≤ 2^22', '(s.reg 6).toNat+size ≤ 2^23'),
 ('2^21 ≤ dst.toNat', '2^20 ≤ dst.toNat'),
 ('dst.toNat+size ≤ 2^22', 'dst.toNat+size ≤ 2^23'),
 ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
 ('(s.reg l).toNat < 2)', '(s.reg l).toNat < 3)'),
 ('< 2^16)', '< 2^17)'),
 ('SailX86.Rel T s σ ∧', 'True ∧'),
 ('(_sourceRoom : size = 0 ∨', '(_sourceRoom : size = 1 ∨'),
 ('(_writeRoom : size = 0 ∨', '(_writeRoom : size = 1 ∨')], cwd=work)


def check_clone_allocate_statements(env, work):
    lean = ["lake", "env", "lean", "-DwarningAsError=true"]
    common = clone_allocate_statement_mutations() + [('SailX86.Rel T out τ ∧', 'True ∧'),
 ('(s.mem.bytes hb 25809)', '(s.mem.bytes hb 25808)'),
 ('hb s.mem footprint', 'hb s.mem (fun _ => True)'),
 ('SailX86.Pages T image hb', 'True'),
 ('SailX86.Pages T image hb', 'SailX86.Pages T image (hb+1)')]
    check_statement(lean, env, "SailCloneAllocateClaims", common + [('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
 ('(a-hb).toNat < 25809', '(a-hb).toNat < 25808'),
 ('SailX86.Has σ s.mem a)', 'True)'),
 ('(_readable : ∀ a ∈ readAddresses, ∀ j < 8,', '(_readable : ∀ a ∈ readAddresses, ∀ j < 7,'),
 ('(_writable : ∀ a ∈ stores, ∀ j < 8,', '(_writable : ∀ a ∈ stores, ∀ j < 7,'),
 ('(_copyReads : ∀ j < size,', '(_copyReads : ∀ j < size-1,'),
 ('(_copyWrites : ∀ j < size,', '(_copyWrites : ∀ j < size-1,')], cwd=work)
    check_statement(lean, env, "SailCloneAllocateHostedClaims", common + [('hb.toNat+25809+14', 'hb.toNat+25809'),
 ('≤ 2^21)', '≤ 2^22)'),
 ('(_readRoom : ∀ a ∈ readAddresses, a.toNat+8 ≤ 2^22)',
  '(_readRoom : ∀ a ∈ readAddresses, a.toNat+4 ≤ 2^22)'),
 ('(_writeRoom : ∀ a ∈ stores, 2^21 ≤ a.toNat ∧ a.toNat+8 ≤ 2^22)',
  '(_writeRoom : ∀ a ∈ stores, 2^21 ≤ a.toNat ∧ a.toNat+4 ≤ 2^22)'),
 ('(s.reg 6).toNat+size ≤ 2^22', '(s.reg 6).toNat+size ≤ 2^23'),
 ('2^21 ≤ b.toNat', '2^20 ≤ b.toNat'),
 ('b.toNat+size ≤ 2^22', 'b.toNat+size ≤ 2^23'),
 ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
 ('(s.reg l).toNat < 2)', '(s.reg l).toNat < 3)'),
 ('< 2^16)', '< 2^17)'),
 ('SailX86.Rel T s σ ∧', 'True ∧')], cwd=work)


def check_copy_body_statements(env, work):
    lean = ["lake", "env", "lean", "-DwarningAsError=true"]
    common = copy_body_statement_mutations() + [('∀ i < 518+14,', '∀ i < 518,'),
     ('T.can (·.x)', 'T.can (·.r)'),
     ('SailX86.Rel T out τ ∧', 'True ∧'),
     ('base s.mem footprint', 'base s.mem (fun _ => True)')]
    check_statement(lean, env, "SailCopyBodyClaims", common + copy_body_code_mutations() + [('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
     ('(_features : ∀ a, (a-base).toNat < 518', '(_features : ∀ a, (a-base).toNat < 517'),
     ('SailX86.Has σ s.mem a)', 'True)'),
     ('(_reads : ∀ j < (s.reg 0).toNat,', '(_reads : ∀ j < (s.reg 0).toNat-1,'),
     ('(_writes : ∀ j < (s.reg 0).toNat,', '(_writes : ∀ j < (s.reg 0).toNat-1,'),
     ('(_stackReads : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152],',
      '(_stackReads : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144],'),
     ('∀ j < 8, T.can (·.r)', '∀ j < 7, T.can (·.r)'),
     ('T.can (·.w)', 'T.can (·.r)')], cwd=work)
    check_statement(lean, env, "SailCopyBodyHostedClaims", common + [('base.toNat+518+14', 'base.toNat+518'),
     ('≤ 2^21)', '≤ 2^22)'),
     ('(s.reg 3).toNat+(s.reg 0).toNat ≤ 2^22', '(s.reg 3).toNat+(s.reg 0).toNat ≤ 2^23'),
     ('(_stackRoom : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152],',
      '(_stackRoom : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144],'),
     ('(s.reg 1).toNat+(s.reg 0).toNat ≤ 2^22', '(s.reg 1).toNat+(s.reg 0).toNat ≤ 2^23'),
     ('2^21 ≤ (s.reg 1).toNat', '2^20 ≤ (s.reg 1).toNat'),
     ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
     ('(s.reg l).toNat < 2)', '(s.reg l).toNat < 3)'),
     ('< 2^16)', '< 2^17)'),
     ('SailX86.Rel T s σ ∧', 'True ∧')], cwd=work)


def check_copy_finish_statements(env, work):
    lean = ["lake", "env", "lean", "-DwarningAsError=true"]
    common = copy_finish_statement_mutations() + [('∀ i < 518+14,', '∀ i < 518,'),
     ('T.can (·.x)', 'T.can (·.r)'),
     ('SailX86.Rel T out τ ∧', 'True ∧'),
     ('base s.mem footprint', 'base s.mem (fun _ => True)')]
    check_statement(lean, env, "SailCopyFinishClaims", common + copy_code_mutations() + [('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
     ('(_features : ∀ a, (a-base).toNat < 518', '(_features : ∀ a, (a-base).toNat < 517'),
     ('SailX86.Has σ s.mem a)', 'True)'),
     ('(_reads : ∀ a ∈ [s.reg 3,q+s.reg 3],', '(_reads : ∀ a ∈ [s.reg 3],'),
     ('(_stackReads : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152],',
      '(_stackReads : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144],'),
     ('(_writes : ∀ a ∈ [s.reg 1,q+s.reg 1],', '(_writes : ∀ a ∈ [s.reg 1],'),
     ('∀ j < 8, T.can (·.w)', '∀ j < 7, T.can (·.w)'),
     ('T.can (·.w)', 'T.can (·.r)')], cwd=work)
    check_statement(lean, env, "SailCopyFinishHostedClaims", common + [('base.toNat+518+14', 'base.toNat+518'),
     ('≤ 2^21)', '≤ 2^22)'),
     ('(_readRoom : ∀ a ∈ [s.reg 3,q+s.reg 3],', '(_readRoom : ∀ a ∈ [s.reg 3],'),
     ('(_stackRoom : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152],',
      '(_stackRoom : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144],'),
     ('(_writeRoom : ∀ a ∈ [s.reg 1,q+s.reg 1],', '(_writeRoom : ∀ a ∈ [s.reg 1],'),
     ('2^21 ≤ a.toNat ∧ a.toNat+8', '2^20 ≤ a.toNat ∧ a.toNat+8'),
     ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
     ('(s.reg l).toNat < 2)', '(s.reg l).toNat < 3)'),
     ('< 2^16)', '< 2^17)'),
     ('SailX86.Rel T s σ ∧', 'True ∧')], cwd=work)


def check_copy_return_statements(env, work):
    lean = ["lake", "env", "lean", "-DwarningAsError=true"]
    common = copy_return_statement_mutations() + [('∀ i < 518+14,', '∀ i < 518,'),
     ('T.can (·.x)', 'T.can (·.r)'),
     ('SailX86.Rel T out τ ∧', 'True ∧'),
     ('out = expected :=', 'out = s :='),
     ('base s.mem footprint', 'base s.mem (fun _ => True)')]
    check_statement(lean, env, "SailCopyReturnClaims", common + [('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
     ('(_features : ∀ a, (a-base).toNat < 518', '(_features : ∀ a, (a-base).toNat < 517'),
     ('SailX86.Has σ s.mem a)', 'True)'),
     ('(_reads : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152],',
      '(_reads : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144],'),
     ('∀ j < 8, T.can (·.r)', '∀ j < 7, T.can (·.r)')], cwd=work)
    check_statement(lean, env, "SailCopyReturnHostedClaims", common + [('base.toNat+518+14', 'base.toNat+518'),
     ('≤ 2^21)', '≤ 2^22)'),
     ('(_readRoom : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152],',
      '(_readRoom : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144],'),
     ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
     ('(s.reg l).toNat < 2)', '(s.reg l).toNat < 3)'),
     ('< 2^16)', '< 2^17)'),
     ('SailX86.Rel T s σ ∧', 'True ∧')], cwd=work)


def check_large_copy_statements(env, work):
    lean = ["lake", "env", "lean", "-DwarningAsError=true"]
    common = large_copy_statement_mutations() + [('∀ i < 518+14,', '∀ i < 518,'),
     ('T.can (·.x)', 'T.can (·.r)'),
     ('SailX86.Rel T out τ ∧', 'True ∧'),
     ('out = expected ∧', 'out = s ∧'),
     ('base s.mem footprint', 'base s.mem (fun _ => True)')]
    check_statement(lean, env, "SailCopyLargeClaims", common + large_copy_code_mutations() + [('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
     ('(_features : ∀ a, (a-base).toNat < 518', '(_features : ∀ a, (a-base).toNat < 517'),
     ('SailX86.Has σ s.mem a)', 'True)'),
     ('(_reads : ∀ a ∈ [s.reg 3,s.reg 3+32,q+s.reg 3,q+(s.reg 3+32)],',
      '(_reads : ∀ a ∈ [s.reg 3,s.reg 3+32,q+s.reg 3],'),
     ('(_writes : ∀ a ∈ [s.reg 1,s.reg 1+32,q+s.reg 1,q+(s.reg 1+32)],',
      '(_writes : ∀ a ∈ [s.reg 1,s.reg 1+32,q+s.reg 1],'),
     ('∀ j < 32, T.can (·.r)', '∀ j < 31, T.can (·.r)'),
     ('∀ j < 32, T.can (·.w)', '∀ j < 31, T.can (·.w)'),
     ('T.can (·.w)', 'T.can (·.r)')], cwd=work)
    check_statement(lean, env, "SailCopyLargeHostedClaims", common + [('base.toNat+518+14', 'base.toNat+518'),
     ('≤ 2^21)', '≤ 2^22)'),
     ('(_readRoom : ∀ a ∈ [s.reg 3,s.reg 3+32,q+s.reg 3,q+(s.reg 3+32)],',
      '(_readRoom : ∀ a ∈ [s.reg 3,s.reg 3+32,q+s.reg 3],'),
     ('(_writeRoom : ∀ a ∈ [s.reg 1,s.reg 1+32,q+s.reg 1,q+(s.reg 1+32)],',
      '(_writeRoom : ∀ a ∈ [s.reg 1,s.reg 1+32,q+s.reg 1],'),
     ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
     ('(s.reg l).toNat < 2)', '(s.reg l).toNat < 3)'),
     ('< 2^16)', '< 2^17)'),
     ('SailX86.Rel T s σ ∧', 'True ∧'),
     ('2^21 ≤ a.toNat', '0 ≤ a.toNat')], cwd=work)


def check_copy_statements(env, work):
    lean = ["lake", "env", "lean", "-DwarningAsError=true"]
    common = copy_statement_mutations() + [
        ('∀ i < 518+14,', '∀ i < 518,'),
        ('T.can (·.x)', 'T.can (·.r)'),
        ('SailX86.Rel T out τ ∧', 'True ∧'),
        ('out = expected ∧', 'out = s ∧'),
        ('base s.mem footprint', 'base s.mem (fun _ => True)'),
    ]
    check_statement(lean, env, "SailCopyClaims", common + copy_code_mutations() + [
        ('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
        ('(_features : ∀ a, (a-base).toNat < 518', '(_features : ∀ a, (a-base).toNat < 517'),
        ('SailX86.Has σ s.mem a)', 'True)'),
        ('(_reads : ∀ a ∈ [s.reg 3,q+s.reg 3],', '(_reads : ∀ a ∈ [s.reg 3],'),
        ('(_writes : ∀ a ∈ [s.reg 1,q+s.reg 1],', '(_writes : ∀ a ∈ [s.reg 1],'),
        ('∀ j < 8, T.can (·.r)', '∀ j < 7, T.can (·.r)'),
        ('∀ j < 8, T.can (·.w)', '∀ j < 7, T.can (·.w)'),
        ('T.can (·.w)', 'T.can (·.r)'),
    ], cwd=work)
    check_statement(lean, env, "SailCopyHostedClaims", common + [
        ('base.toNat+518+14', 'base.toNat+518'),
        ('≤ 2^21)', '≤ 2^22)'),
        ('(_readRoom : ∀ a ∈ [s.reg 3,q+s.reg 3],', '(_readRoom : ∀ a ∈ [s.reg 3],'),
        ('(_writeRoom : ∀ a ∈ [s.reg 1,q+s.reg 1],', '(_writeRoom : ∀ a ∈ [s.reg 1],'),
        ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
        ('(s.reg l).toNat < 2)', '(s.reg l).toNat < 3)'),
        ('< 2^16)', '< 2^17)'),
        ('SailX86.Rel T s σ ∧', 'True ∧'),
        ('2^21 ≤ a.toNat', '0 ≤ a.toNat'),
    ], cwd=work)


def check_vector_copy_statements(env, work):
    lean = ["lake", "env", "lean", "-DwarningAsError=true"]
    common = vector_copy_statement_mutations() + [
        ('∀ i < 518+14,', '∀ i < 518,'),
        ('T.can (·.x)', 'T.can (·.r)'),
        ('SailX86.Rel T out τ ∧', 'True ∧'),
        ('out = expected ∧', 'out = s ∧'),
        ('base s.mem footprint', 'base s.mem (fun _ => True)'),
    ]
    check_statement(lean, env, "SailCopyVectorClaims", common + vector_copy_code_mutations() + [
        ('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
        ('(_features : ∀ a, (a-base).toNat < 518', '(_features : ∀ a, (a-base).toNat < 517'),
        ('SailX86.Has σ s.mem a)', 'True)'),
        ('(_reads : ∀ a ∈ [s.reg 3,q+s.reg 3],', '(_reads : ∀ a ∈ [s.reg 3],'),
        ('(_writes : ∀ a ∈ [s.reg 1,q+s.reg 1],', '(_writes : ∀ a ∈ [s.reg 1],'),
        ('∀ j < w, T.can (·.r)', '∀ j < w-1, T.can (·.r)'),
        ('∀ j < w, T.can (·.w)', '∀ j < w-1, T.can (·.w)'),
        ('T.can (·.w)', 'T.can (·.r)'),
    ], cwd=work)
    check_statement(lean, env, "SailCopyVectorHostedClaims", common + [
        ('base.toNat+518+14', 'base.toNat+518'),
        ('≤ 2^21)', '≤ 2^22)'),
        ('(_readRoom : ∀ a ∈ [s.reg 3,q+s.reg 3],', '(_readRoom : ∀ a ∈ [s.reg 3],'),
        ('(_writeRoom : ∀ a ∈ [s.reg 1,q+s.reg 1],', '(_writeRoom : ∀ a ∈ [s.reg 1],'),
        ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
        ('(s.reg l).toNat < 2)', '(s.reg l).toNat < 3)'),
        ('< 2^16)', '< 2^17)'),
        ('SailX86.Rel T s σ ∧', 'True ∧'),
        ('2^21 ≤ a.toNat', '0 ≤ a.toNat'),
    ], cwd=work)


def check_slots_allocate_statements(env, work):
    lean = ["lake", "env", "lean", "-DwarningAsError=true"]
    check_statement(lean, env, "SailSlotsAllocateClaims", slots_allocate_statement_mutations() + [
        ('(_entryCode : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48],', '(_entryCode : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24],'),
        ('(_entryCode : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48], ∀ i < 177,', '(_entryCode : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48], ∀ i < 176,'),
        ('(_wrapperCode : ∀ i < 39, 8 ≤', '(_wrapperCode : ∀ i < 38, 8 ≤'),
        ('(_wrapperCode : ∀ i < 39, 8 ≤', '(_wrapperCode : ∀ i < 39, 7 ≤'),
        ('(wb+48).toNat+172 ≤', '(wb+48).toNat+171 ≤'),
        ('(_heapCode : ∀ a ∈ [p+16,p+24],', '(_heapCode : ∀ a ∈ [p+16],'),
        ('∀ i < 392, 8 ≤', '∀ i < 391, 8 ≤'),
        ('∀ i < 392, 8 ≤', '∀ i < 392, 7 ≤'),
        ('(_keepWrapper : ∀ a ∈ [p+16,p+24],', '(_keepWrapper : ∀ a ∈ [p+16],'),
        ('(_keepWrapper : ∀ a ∈ [p+16,p+24], ∀ i < 39,', '(_keepWrapper : ∀ a ∈ [p+16,p+24], ∀ i < 38,'),
        ('(_countSeparate : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48],', '(_countSeparate : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24],'),
        ('(_resumeReads : (∀ j < 8,', '(_resumeReads : (∀ j < 7,'),
        ('8 ≤ (s.reg 4-24+BitVec.ofNat 64 j-s.reg 7)', '8 ≤ (s.reg 4-16+BitVec.ofNat 64 j-s.reg 7)'),
        ('(∀ a ∈ [s.reg 7,s.reg 7+8], ∀ j < 8,', '(∀ a ∈ [s.reg 7], ∀ j < 8,'),
        ('(∀ a ∈ [s.reg 7,s.reg 7+8,s.reg 7+16], ∀ j < 8,', '(∀ a ∈ [s.reg 7,s.reg 7+8], ∀ j < 8,'),
        ('out.reg 0 = ProcessorSlots.growthWanted s', 'out.reg 0 = s.reg 6'),
        ('out.reg 2 = s.reg 7', 'out.reg 2 = s.reg 7+8'),
        ('out.reg 4 = s.reg 4+8', 'out.reg 4 = s.reg 4+16'),
        ('out.rip = s.mem.word (s.reg 4) 8 0', 'out.rip = s.mem.word (s.reg 4) 4 0'),
        ('.write (s.reg 7) 8 [b]', '.write (s.reg 7) 8 [p]'),
        ('(s.reg 7+8) 8 [ProcessorSlots.growthWanted s]', '(s.reg 7+8) 8 [s.reg 6]'),
        ('.write (s.reg 7+16) 8 [s.reg 6]', '.write (s.reg 7+16) 8 [s.reg 6+1]'),
        ('(out.mem.word (s.reg 7+16) 8 0).toNat', '(out.mem.word (s.reg 7+8) 8 0).toNat'),
        ('(s.reg 6).toNat ≤ (out.reg 0).toNat', '(s.reg 6).toNat < (out.reg 0).toNat'),
        ('[126,131,136,139,144,148,153,156,19,23]', '[126,131,136,139,144,148,153,156,19]'),
        ('else [s.reg 4-8,s.reg 4-24,s.reg 4-16,s.reg 7+16,s.reg 4]', 'else [s.reg 4-8,s.reg 4-24,s.reg 4-16,s.reg 7+16]'),
        ('(_slotsCode : ∀ a ∈ [s.reg 4-64,p+16,p+24],', '(_slotsCode : ∀ a ∈ [p+16,p+24],'),
        ('(_slotsCode : ∀ a ∈ [s.reg 4-64,p+16,p+24], ∀ i < 177,', '(_slotsCode : ∀ a ∈ [s.reg 4-64,p+16,p+24], ∀ i < 176,'),
        ('(_resumeCode : ∀ a ∈ [s.reg 7,s.reg 7+8,s.reg 7+16],', '(_resumeCode : ∀ a ∈ [s.reg 7,s.reg 7+8],'),
        ('(_resumeCode : ∀ a ∈ [s.reg 7,s.reg 7+8,s.reg 7+16], ∀ i < 177,', '(_resumeCode : ∀ a ∈ [s.reg 7,s.reg 7+8,s.reg 7+16], ∀ i < 176,'),
        ('let image := ProcessorRun.image (s.mem.bytes hb 25809)', 'let image := ProcessorRun.image (s.mem.bytes hb 25808)'),
        ('let image := ProcessorRun.image (s.mem.bytes hb 25809)', 'let image := ProcessorRun.image (s.mem.bytes base 25809)'),
        ('(s.mem.bytes hb 25809).length+14', '(s.mem.bytes hb 25809).length'),
        ('T.can (·.x)', 'T.can (·.r)'),
        ('SailX86.Rel T out τ ∧', 'True ∧'),
        ('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
        ('(_features : ∀ a, (a-hb).toNat < 25809', '(_features : ∀ a, (a-hb).toNat < 25808'),
        ('SailX86.Has σ s.mem a)', 'True)'),
        ('∀ j < 8, T.can (·.r)', '∀ j < 7, T.can (·.r)'),
        ('∀ j < 8, T.can (·.w)', '∀ j < 7, T.can (·.w)'),
        ('T.can (·.w)', 'T.can (·.r)'),
        ('(_readable : ∀ a ∈ [s.reg 7,s.reg 7+8,s.reg 7+16,t,k*8+(h+32),p+16,b,p+24,s.reg 4-64,s.reg 4-48,s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4]', '(_readable : ∀ a ∈ [s.reg 7,s.reg 7+8,s.reg 7+16,t,k*8+(h+32),p+16,b,p+24,s.reg 4-48,s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4]'),
        ('(_readable : ∀ a ∈ [s.reg 7,s.reg 7+8,s.reg 7+16,t,k*8+(h+32),p+16,b,p+24,s.reg 4-64,s.reg 4-48,s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4]', '(_readable : ∀ a ∈ [s.reg 7,s.reg 7+8,s.reg 7+16,t,k*8+(h+32),p+16,b,p+24,s.reg 4-64,s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4]'),
        ('(_readable : ∀ a ∈ [s.reg 7,s.reg 7+8,s.reg 7+16,t,k*8+(h+32),p+16,b,p+24,s.reg 4-64,s.reg 4-48,s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4]', '(_readable : ∀ a ∈ [s.reg 7,s.reg 7+8,s.reg 7+16,t,k*8+(h+32),p+16,b,p+24,s.reg 4-64,s.reg 4-48,s.reg 4-24,s.reg 4-16,s.reg 4-8]'),
        ('(_writable : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48,s.reg 4-64,p+16,p+24,s.reg 7,s.reg 7+8,s.reg 7+16]', '(_writable : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48,p+16,p+24,s.reg 7,s.reg 7+8,s.reg 7+16]'),
        ('(_writable : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48,s.reg 4-64,p+16,p+24,s.reg 7,s.reg 7+8,s.reg 7+16]', '(_writable : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48,s.reg 4-64,p+16,s.reg 7,s.reg 7+8,s.reg 7+16]'),
        ('(_writable : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48,s.reg 4-64,p+16,p+24,s.reg 7,s.reg 7+8,s.reg 7+16]', '(_writable : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48,s.reg 4-64,p+16,p+24,s.reg 7,s.reg 7+8]'),
    ], cwd=work)
    check_statement(lean, env, "SailSlotsAllocateHostedClaims", slots_allocate_statement_mutations() + [
        ('(_countSeparate : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48],', '(_countSeparate : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24],'),
        ('(_resumeReads : (∀ j < 8,', '(_resumeReads : (∀ j < 7,'),
        ('8 ≤ (s.reg 4-24+BitVec.ofNat 64 j-s.reg 7)', '8 ≤ (s.reg 4-16+BitVec.ofNat 64 j-s.reg 7)'),
        ('(∀ a ∈ [s.reg 7,s.reg 7+8], ∀ j < 8,', '(∀ a ∈ [s.reg 7], ∀ j < 8,'),
        ('(∀ a ∈ [s.reg 7,s.reg 7+8,s.reg 7+16], ∀ j < 8,', '(∀ a ∈ [s.reg 7,s.reg 7+8], ∀ j < 8,'),
        ('out.reg 0 = ProcessorSlots.growthWanted s', 'out.reg 0 = s.reg 6'),
        ('out.reg 2 = s.reg 7', 'out.reg 2 = s.reg 7+8'),
        ('out.reg 4 = s.reg 4+8', 'out.reg 4 = s.reg 4+16'),
        ('out.rip = s.mem.word (s.reg 4) 8 0', 'out.rip = s.mem.word (s.reg 4) 4 0'),
        ('.write (s.reg 7) 8 [b]', '.write (s.reg 7) 8 [p]'),
        ('(s.reg 7+8) 8 [ProcessorSlots.growthWanted s]', '(s.reg 7+8) 8 [s.reg 6]'),
        ('.write (s.reg 7+16) 8 [s.reg 6]', '.write (s.reg 7+16) 8 [s.reg 6+1]'),
        ('(out.mem.word (s.reg 7+16) 8 0).toNat', '(out.mem.word (s.reg 7+8) 8 0).toNat'),
        ('(s.reg 6).toNat ≤ (out.reg 0).toNat', '(s.reg 6).toNat < (out.reg 0).toNat'),
        ('[126,131,136,139,144,148,153,156,19,23]', '[126,131,136,139,144,148,153,156,19]'),
        ('else [s.reg 4-8,s.reg 4-24,s.reg 4-16,s.reg 7+16,s.reg 4]', 'else [s.reg 4-8,s.reg 4-24,s.reg 4-16,s.reg 7+16]'),
        ('let image := ProcessorRun.image (s.mem.bytes hb 25809)', 'let image := ProcessorRun.image (s.mem.bytes hb 25808)'),
        ('let image := ProcessorRun.image (s.mem.bytes hb 25809)', 'let image := ProcessorRun.image (s.mem.bytes base 25809)'),
        ('(s.mem.bytes hb 25809).length+14', '(s.mem.bytes hb 25809).length'),
        ('T.can (·.x)', 'T.can (·.r)'),
        ('SailX86.Rel T out τ ∧', 'True ∧'),
        ('hb.toNat+25809+14', 'hb.toNat+25809'),
        ('≤ 2^21)', '≤ 2^22)'),
        ('2^21 ≤ a.toNat', '0 ≤ a.toNat'),
        ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
        ('< 2^16)', '< 2^17)'),
        ('SailX86.Rel T s σ ∧', 'True ∧'),
        ('(_readRoom : ∀ a ∈ [s.reg 7,s.reg 7+8,s.reg 7+16,t,k*8+(h+32),p+16,b,p+24,s.reg 4-64,s.reg 4-48,s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4]', '(_readRoom : ∀ a ∈ [s.reg 7,s.reg 7+8,s.reg 7+16,t,k*8+(h+32),p+16,b,p+24,s.reg 4-48,s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4]'),
        ('(_readRoom : ∀ a ∈ [s.reg 7,s.reg 7+8,s.reg 7+16,t,k*8+(h+32),p+16,b,p+24,s.reg 4-64,s.reg 4-48,s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4]', '(_readRoom : ∀ a ∈ [s.reg 7,s.reg 7+8,s.reg 7+16,t,k*8+(h+32),p+16,b,p+24,s.reg 4-64,s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4]'),
        ('(_readRoom : ∀ a ∈ [s.reg 7,s.reg 7+8,s.reg 7+16,t,k*8+(h+32),p+16,b,p+24,s.reg 4-64,s.reg 4-48,s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4]', '(_readRoom : ∀ a ∈ [s.reg 7,s.reg 7+8,s.reg 7+16,t,k*8+(h+32),p+16,b,p+24,s.reg 4-64,s.reg 4-48,s.reg 4-24,s.reg 4-16,s.reg 4-8]'),
        ('(_writeRoom : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48,s.reg 4-64,p+16,p+24,s.reg 7,s.reg 7+8,s.reg 7+16]', '(_writeRoom : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48,p+16,p+24,s.reg 7,s.reg 7+8,s.reg 7+16]'),
        ('(_writeRoom : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48,s.reg 4-64,p+16,p+24,s.reg 7,s.reg 7+8,s.reg 7+16]', '(_writeRoom : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48,s.reg 4-64,p+16,s.reg 7,s.reg 7+8,s.reg 7+16]'),
        ('(_writeRoom : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48,s.reg 4-64,p+16,p+24,s.reg 7,s.reg 7+8,s.reg 7+16]', '(_writeRoom : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48,s.reg 4-64,p+16,p+24,s.reg 7,s.reg 7+8]'),
    ], cwd=work)


def check_resize_wrapper_statements(env, work):
    lean = ["lake", "env", "lean", "-DwarningAsError=true"]
    check_statement(lean, env, "SailResizeOrAbortAllocateClaims", resize_wrapper_statement_mutations() + [
        ('(_entryCode : ∀ i < 39, 8 ≤', '(_entryCode : ∀ i < 38, 8 ≤'),
        ('(_entryCode : ∀ i < 39, 8 ≤', '(_entryCode : ∀ i < 39, 7 ≤'),
        ('(base+48).toNat+172 ≤', '(base+48).toNat+171 ≤'),
        ('(_heapCode : ∀ a ∈ [p+16,p+24],', '(_heapCode : ∀ a ∈ [p+16],'),
        ('∀ i < 392, 8 ≤', '∀ i < 391, 8 ≤'),
        ('∀ i < 392, 8 ≤', '∀ i < 392, 7 ≤'),
        ('(_keepCode : ∀ a ∈ [p+16,p+24],', '(_keepCode : ∀ a ∈ [p+16],'),
        ('(_keepCode : ∀ a ∈ [p+16,p+24], ∀ i < 39,', '(_keepCode : ∀ a ∈ [p+16,p+24], ∀ i < 38,'),
        ('let image := ProcessorRun.image (s.mem.bytes hb 4044)', 'let image := ProcessorRun.image (s.mem.bytes hb 4043)'),
        ('let image := ProcessorRun.image (s.mem.bytes hb 4044)', 'let image := ProcessorRun.image (s.mem.bytes base 4044)'),
        ('(s.mem.bytes hb 4044).length+14', '(s.mem.bytes hb 4044).length'),
        ('T.can (·.x)', 'T.can (·.r)'),
        ('SailX86.Rel T out τ ∧', 'True ∧'),
        ('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
        ('(_features : ∀ a, (a-hb).toNat < 4044', '(_features : ∀ a, (a-hb).toNat < 4043'),
        ('SailX86.Has σ s.mem a)', 'True)'),
        ('(_reads : ∀ a ∈ [t,k*8+(h+32),p+16,b,p+24,s.reg 4-16,s.reg 4],', '(_reads : ∀ a ∈ [t,k*8+(h+32),p+16,b,p+24,s.reg 4-16],'),
        ('(_reads : ∀ a ∈ [t,k*8+(h+32),p+16,b,p+24,s.reg 4-16,s.reg 4],', '(_reads : ∀ a ∈ [t,k*8+(h+32),p+16,b,p+24,s.reg 4],'),
        ('(_writes : ∀ a ∈ [s.reg 4-16,p+16,p+24],', '(_writes : ∀ a ∈ [p+16,p+24],'),
        ('(_writes : ∀ a ∈ [s.reg 4-16,p+16,p+24],', '(_writes : ∀ a ∈ [s.reg 4-16,p+16],'),
        ('∀ j < 8, T.can (·.r)', '∀ j < 7, T.can (·.r)'),
        ('∀ j < 8, T.can (·.w)', '∀ j < 7, T.can (·.w)'),
        ('T.can (·.w)', 'T.can (·.r)'),
    ], cwd=work)
    check_statement(lean, env, "SailResizeOrAbortAllocateHostedClaims", resize_wrapper_statement_mutations() + [
        ('let image := ProcessorRun.image (s.mem.bytes hb 4044)', 'let image := ProcessorRun.image (s.mem.bytes hb 4043)'),
        ('let image := ProcessorRun.image (s.mem.bytes hb 4044)', 'let image := ProcessorRun.image (s.mem.bytes base 4044)'),
        ('(s.mem.bytes hb 4044).length+14', '(s.mem.bytes hb 4044).length'),
        ('T.can (·.x)', 'T.can (·.r)'),
        ('SailX86.Rel T out τ ∧', 'True ∧'),
        ('hb.toNat+4044+14', 'hb.toNat+4044'),
        ('≤ 2^21)', '≤ 2^22)'),
        ('(_readRoom : ∀ a ∈ [t,k*8+(h+32),p+16,b,p+24,s.reg 4-16,s.reg 4],', '(_readRoom : ∀ a ∈ [t,k*8+(h+32),p+16,b,p+24,s.reg 4-16],'),
        ('(_readRoom : ∀ a ∈ [t,k*8+(h+32),p+16,b,p+24,s.reg 4-16,s.reg 4],', '(_readRoom : ∀ a ∈ [t,k*8+(h+32),p+16,b,p+24,s.reg 4],'),
        ('(_writeRoom : ∀ a ∈ [s.reg 4-16,p+16,p+24],', '(_writeRoom : ∀ a ∈ [p+16,p+24],'),
        ('(_writeRoom : ∀ a ∈ [s.reg 4-16,p+16,p+24],', '(_writeRoom : ∀ a ∈ [s.reg 4-16,p+16],'),
        ('2^21 ≤ a.toNat', '0 ≤ a.toNat'),
        ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
        ('< 2^16)', '< 2^17)'),
        ('SailX86.Rel T s σ ∧', 'True ∧'),
    ], cwd=work)


def check_heap_statements(env, work):
    lean = ["lake", "env", "lean", "-DwarningAsError=true"]
    check_statement(lean, env, "SailResizeHeapClaims", resize_heap_statement_mutations() + [
        ('base.toNat + 172 ≤', 'base.toNat + 171 ≤'),
        ('(_code : ∀ a ∈ [p+16,p+24],', '(_code : ∀ a ∈ [p+16],'),
        ('∀ i < 392, 8 ≤', '∀ i < 391, 8 ≤'),
        ('∀ i < 392, 8 ≤', '∀ i < 392, 7 ≤'),
        ('let image := ProcessorRun.image (s.mem.bytes hb 4044)', 'let image := ProcessorRun.image (s.mem.bytes hb 4043)'),
        ('let image := ProcessorRun.image (s.mem.bytes hb 4044)', 'let image := ProcessorRun.image (s.mem.bytes base 4044)'),
        ('(s.mem.bytes hb 4044).length+14', '(s.mem.bytes hb 4044).length'),
        ('T.can (·.x)', 'T.can (·.r)'),
        ('SailX86.Rel T out τ ∧', 'True ∧'),
        ('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
        ('(_features : ∀ a, (a-hb).toNat < 4044', '(_features : ∀ a, (a-hb).toNat < 4043'),
        ('SailX86.Has σ s.mem a)', 'True)'),
        ('(_reads : ∀ a ∈ [t,k*8+(h+32),p+16,b,p+24,s.reg 4],', '(_reads : ∀ a ∈ [t,k*8+(h+32),p+16,b,p+24],'),
        ('(_writes : ∀ a ∈ [p+16,p+24],', '(_writes : ∀ a ∈ [p+16],'),
        ('∀ j < 8, T.can (·.r)', '∀ j < 7, T.can (·.r)'),
        ('∀ j < 8, T.can (·.w)', '∀ j < 7, T.can (·.w)'),
        ('T.can (·.w)', 'T.can (·.r)'),
    ], cwd=work)
    check_statement(lean, env, "SailResizeHeapHostedClaims", resize_heap_statement_mutations() + [
        ('let image := ProcessorRun.image (s.mem.bytes hb 4044)', 'let image := ProcessorRun.image (s.mem.bytes hb 4043)'),
        ('let image := ProcessorRun.image (s.mem.bytes hb 4044)', 'let image := ProcessorRun.image (s.mem.bytes base 4044)'),
        ('(s.mem.bytes hb 4044).length+14', '(s.mem.bytes hb 4044).length'),
        ('T.can (·.x)', 'T.can (·.r)'),
        ('SailX86.Rel T out τ ∧', 'True ∧'),
        ('hb.toNat + 4044 + 14', 'hb.toNat + 4044'),
        ('≤ 2^21)', '≤ 2^22)'),
        ('(_readRoom : ∀ a ∈ [t,k*8+(h+32),p+16,b,p+24,s.reg 4],', '(_readRoom : ∀ a ∈ [t,k*8+(h+32),p+16,b,p+24],'),
        ('(_writeRoom : ∀ a ∈ [p+16,p+24],', '(_writeRoom : ∀ a ∈ [p+16],'),
        ('2^21 ≤ a.toNat', '0 ≤ a.toNat'),
        ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
        ('< 2^16)', '< 2^17)'),
        ('SailX86.Rel T s σ ∧', 'True ∧'),
    ], cwd=work)
    check_statement(lean, env, "SailHeapClaims", heap_statement_mutations() + [
        ('∀ i < 392, 8 ≤', '∀ i < 391, 8 ≤'),
        ('∀ i < 392, 8 ≤', '∀ i < 392, 7 ≤'),
        ('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
        ('i < 392+14', 'i < 392'),
        ('T.can (·.x)', 'T.can (·.r)'),
        ('(a-base).toNat < 392', '(a-base).toNat < 391'),
        ('SailX86.Has σ s.mem a)', 'True)'),
        ('(_reads : ∀ a ∈ [t,k*8+(h+32),p+16,b,p+24,s.reg 4],', '(_reads : ∀ a ∈ [t,k*8+(h+32),p+16,b,p+24],'),
        ('(_writes : ∀ a ∈ [p+16,p+24],', '(_writes : ∀ a ∈ [p+16],'),
        ('T.can (·.w)', 'T.can (·.r)'),
        ('SailX86.Rel T out τ', 'True'),
    ], cwd=work)
    check_statement(lean, env, "SailHeapHostedClaims", heap_statement_mutations() + [
        ('base.toNat + 392 + 14', 'base.toNat + 392'),
        ('≤ 2^21)', '≤ 2^22)'),
        ('(_readRoom : ∀ a ∈ [t,k*8+(h+32),p+16,b,p+24,s.reg 4],', '(_readRoom : ∀ a ∈ [t,k*8+(h+32),p+16,b,p+24],'),
        ('(_writeRoom : ∀ a ∈ [p+16,p+24],', '(_writeRoom : ∀ a ∈ [p+16],'),
        ('2^21 ≤ a.toNat', '0 ≤ a.toNat'),
        ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
        ('< 2^16)', '< 2^17)'),
        ('SailX86.Rel T s σ ∧', 'True ∧'),
        ('i < 392+14', 'i < 392'),
        ('T.can (·.x)', 'T.can (·.r)'),
        ('SailX86.Rel T out τ', 'True'),
    ], cwd=work)


def check_slots_resume_statements(env, work):
    common = [
        ('(_pc :', '(_fixed : base = 0) (_pc :'),
        ('(_loaded : (ProcessorRun.image bs).In base s.mem)', '(_loaded : True)'),
        ('s.rip = base+126)', 's.rip = base+125)'),
        ('(_stack : ResumeSeparate s)', '(_stack : True)'),
        ('k < 177+14', 'k < 177'),
        ('T.can (·.x)', 'T.can (·.r)'),
        ('Observer.standard', '[]'),
        ('(ProcessorRun.image bs) base s.mem', '(ProcessorRun.image bs) (base+1) s.mem'),
        ('e.size = 0 ∧ e.isStore = false', 'e.size = 0 ∧ True'),
        ('e.size = 8 ∧', 'e.size = 4 ∧'),
        ('then [descriptor s,descriptor s+8,descriptor s+16]', 'then [descriptor s,descriptor s+8]'),
        ('else [s.reg 4+32,s.reg 4+16,s.reg 4+24,descriptor s+16,s.reg 4+40]',
         'else [s.reg 4+32,s.reg 4+16,s.reg 4+24,descriptor s+16]'),
        ('(e.rip-base).toNat ∈ [126,131,136,139,144,148,153,156,19,23]',
         '(e.rip-base).toNat ∈ [126,131,136,139,144,148,153,156,19,175]'),
        ('s σ es (resumeOutput s) τ', 's σ es s τ'),
        ('SailX86.Rel T (resumeOutput s) τ', 'True'),
    ]
    check_statement(['lake', 'env', 'lean', '-DwarningAsError=true'], env, 'SailSlotsResumeClaims', common + [
        ('∀ k < 177,', '∀ k < 176,'),
        ('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
        ('(a-base).toNat ∈ [126,131,136,139,144,148,153,156,19,23]',
         '(a-base).toNat ∈ [126,131,136,139,144,148,153,156,19]'),
        ('SailX86.Has σ s.mem a)', 'True)'),
        ('∀ j < 8, T.can (·.r)', '∀ j < 7, T.can (·.r)'),
        ('∀ j < 8, T.can (·.w)', '∀ j < 7, T.can (·.w)'),
        ('T.can (·.w)', 'T.can (·.r)'),
        ('8 ≤ (base+BitVec.ofNat 64 k-a)', '8 ≤ (base+BitVec.ofNat 64 k+a)'),
    ], cwd=work)
    check_statement(['lake', 'env', 'lean', '-DwarningAsError=true'], env, 'SailSlotsResumeHostedClaims', common + [
        ('base.toNat + 177 + 14', 'base.toNat + 177'),
        ('≤ 2^21)', '≤ 2^22)'),
        ('(_readRoom : ∀ a ∈ [s.reg 4+32,s.reg 4+16,s.reg 4+24,descriptor s+16,s.reg 4+40]',
         '(_readRoom : ∀ a ∈ [s.reg 4+32,s.reg 4+16,s.reg 4+24,descriptor s+16]'),
        ('2^21 ≤ a.toNat', '0 ≤ a.toNat'),
        ('∧ a.toNat+8 ≤ 2^22)', '∧ a.toNat+7 ≤ 2^22)'),
        ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
        ('< 2^16)', '< 2^17)'),
        ('SailX86.Rel T s σ ∧', 'True ∧'),
    ], cwd=work)


def check_slots_enter_statements(env, work):
    common = [
        ('(_pc :', '(_fixed : base = 0) (_pc :'),
        ('(_loaded : (ProcessorRun.image bs).In base s.mem)', '(_loaded : True)'),
        ('s.rip = base)', 's.rip = base+1)'),
        ('(_stack : StackRoom s)', '(_stack : True)'),
        ('(_pointer : PointerSeparate s)', '(_pointer : True)'),
        ('k < 177+14', 'k < 177'),
        ('T.can (·.x)', 'T.can (·.r)'),
        ('Observer.standard', '[]'),
        ('(ProcessorRun.image bs) base s.mem', '(ProcessorRun.image bs) (base+1) s.mem'),
        ('e.size = 0 ∧ e.isStore = false', 'e.size = 0 ∧ True'),
        ('e.size = 8 ∧', 'e.size = 4 ∧'),
        ('then [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48]', 'then [s.reg 4-16,s.reg 4-8,s.reg 4-24]'),
        ('else [s.reg 7+16,s.reg 7+8,s.reg 7]', 'else [s.reg 7+16,s.reg 7+8]'),
        ('(e.rip-base).toNat < 126', '(e.rip-base).toNat < 177'),
        ('s σ es (entryOutput base s) τ', 's σ es s τ'),
        ('SailX86.Rel T (entryOutput base s) τ', 'True'),
    ]
    for conditional, hosted, state, inputs in [
        ('SailSlotsEnterClaims', 'SailSlotsEnterHostedClaims', 'entryOutput', [
            ('(_empty : Empty s)', '(_empty : True)'),
            ('(_nonzero : s.reg 6 ≠ 0)', '(_nonzero : s.reg 5 ≠ 0)')]),
        ('SailSlotsEnterGrowthClaims', 'SailSlotsGrowthHostedClaims', 'growthOutput', [
            ('(_growth : GrowthRoom s)', '(_growth : True)')]),
    ]:
        changes = [(a.replace('entryOutput', state), b.replace('entryOutput', state))
                   for a, b in common] + inputs
        check_statement(['lake', 'env', 'lean', '-DwarningAsError=true'], env, conditional, changes + [
            ('∀ k < 177,', '∀ k < 176,'),
            ('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
            ('(a-base).toNat < 126', '(a-base).toNat < 121'),
            ('SailX86.Has σ s.mem a)', 'True)'),
            ('∀ j < 8, T.can (·.r)', '∀ j < 7, T.can (·.r)'),
            ('∀ j < 8, T.can (·.w)', '∀ j < 7, T.can (·.w)'),
            ('T.can (·.w)', 'T.can (·.r)'),
            ('8 ≤ (base+BitVec.ofNat 64 k-a)', '8 ≤ (base+BitVec.ofNat 64 k+a)'),
        ], cwd=work)
        check_statement(['lake', 'env', 'lean', '-DwarningAsError=true'], env, hosted, changes + [
            ('base.toNat + 177 + 14', 'base.toNat + 177'),
            ('≤ 2^21)', '≤ 2^22)'),
            ('(_readRoom : ∀ a ∈ [s.reg 7+16,s.reg 7+8,s.reg 7]', '(_readRoom : ∀ a ∈ [s.reg 7+16,s.reg 7+8]'),
            ('2^21 ≤ a.toNat', '0 ≤ a.toNat'),
            ('∧ a.toNat+8 ≤ 2^22)', '∧ a.toNat+7 ≤ 2^22)'),
            ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
            ('< 2^16)', '< 2^17)'),
            ('SailX86.Rel T s σ ∧', 'True ∧'),
        ], cwd=work)


def check_slots_statements(env, work):
    check_slots_enter_statements(env, work)
    check_slots_resume_statements(env, work)
    common = [
        ('(_pc :', '(_fixed : base = 0) (_pc :'),
        ('(_loaded : (ProcessorRun.image bs).In base s.mem)', '(_loaded : True)'),
        ('s.rip = base)', 's.rip = base+1)'),
        ('(_room : Room s)', '(_room : True)'),
        ('(_return : ReturnSeparate s)', '(_return : True)'),
        ('k < 177+14', 'k < 177'),
        ('T.can (·.x)', 'T.can (·.r)'),
        ('Observer.standard', '[]'),
        ('(ProcessorRun.image bs) base s.mem', '(ProcessorRun.image bs) (base+1) s.mem'),
        ('e.size = 0 ∧ e.isStore = false', 'e.size = 0 ∧ True'),
        ('e.size = 8 ∧', 'e.size = 4 ∧'),
        ('then e.addr = s.reg 7+16', 'then e.addr = s.reg 7+8'),
        ('(e.rip-base).toNat < 24', '(e.rip-base).toNat < 177'),
        ('s σ es (output s) τ', 's σ es s τ'),
        ('SailX86.Rel T (output s) τ', 'True'),
    ]
    check_statement(['lake', 'env', 'lean', '-DwarningAsError=true'], env, 'SailSlotsClaims', common + [
        ('(_code : ∀ k < 177,', '(_code : ∀ k < 176,'),
        ('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
        ('(a-base).toNat < 24', '(a-base).toNat < 23'),
        ('SailX86.Has σ s.mem a)', 'True)'),
        ('∀ j < 8, T.can (·.r)', '∀ j < 7, T.can (·.r)'),
        ('(_writes : ∀ j < 8,', '(_writes : ∀ j < 7,'),
        ('T.can (·.w)', 'T.can (·.r)'),
    ], cwd=work)
    check_statement(['lake', 'env', 'lean', '-DwarningAsError=true'], env, 'SailSlotsHostedClaims', common + [
        ('base.toNat + 177 + 14', 'base.toNat + 177'),
        ('≤ 2^21)', '≤ 2^22)'),
        ('a.toNat+8 ≤ 2^22', 'a.toNat+7 ≤ 2^22'),
        ('2^21 ≤ (s.reg 7+16).toNat', '0 ≤ (s.reg 7+16).toNat'),
        ('(s.reg 7+16).toNat+8', '(s.reg 7+16).toNat+7'),
        ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
        ('< 2^16)', '< 2^17)'),
        ('SailX86.Rel T s σ ∧', 'True ∧'),
    ], cwd=work)


def check_call_statements(env, work):
    common = [
        ('(_pc :', '(_fixed : base = 0) (_pc :'),
        ('(_loaded : (ProcessorRun.image bs).In base s.mem)', '(_loaded : True)'),
        ('Observer.standard', '[]'),
        ('(ProcessorRun.image bs) base s.mem', '(ProcessorRun.image bs) (base+1) s.mem'),
        ('e.size = 0 ∧ e.isStore = false', 'e.size = 0 ∧ True'),
        ('e.size = 8 ∧', 'e.size = 4 ∧'),
        ('e.addr ∈ if e.isStore', 'e.addr ∈ if !e.isStore'),
        ('k < 117+14', 'k < 117'),
        ('T.can (·.x)', 'T.can (·.r)'),
    ]
    conditional = [
        ('(_relation : SailX86.Rel T s σ)', '(_relation : True)'),
        ('∀ k < 117, 8 ≤', '∀ k < 117, 7 ≤'),
        ('∀ k < 117,', '∀ k < 116,'),
        ('base+BitVec.ofNat 64 k-a', 'base+BitVec.ofNat 64 k+a'),
        ('(a-base).toNat < 117', '(a-base).toNat < 116'),
        ('SailX86.Has σ s.mem a)', 'True)'),
        ('T.can (·.w)', 'T.can (·.r)'),
    ]
    hosted = [
        ('base.toNat + 117 + 14', 'base.toNat + 117'),
        ('≤ 2^21)', '≤ 2^22)'),
        ('2^21 ≤ a.toNat', '0 ≤ a.toNat'),
        ('a.toNat ∧ a.toNat+8', 'a.toNat ∧ a.toNat+7'),
        ('[Loc.cf,Loc.zf,Loc.sf,Loc.of]', '[Loc.cf,Loc.zf,Loc.sf]'),
        ('< 2^16)', '< 2^17)'),
        ('SailX86.Rel T s σ ∧', 'True ∧'),
    ]
    for name, state, stores, pc in [('Enter', 'entryState', 'entryStores', 'base'),
                                    ('Resume', 'resumeState', 'resumeStores', 'base+74')]:
        outcome = [
            (f's.rip = {pc})', f's.rip = {pc}+1)'),
            (f'es ({state} base s) τ', f'es ({state} (base+1) s) τ'),
            (f'SailX86.Rel T ({state} base s) τ', 'True'),
        ]
        for is_hosted in (False, True):
            suffix = 'Hosted' if is_hosted else ''
            changes = common + outcome + (hosted if is_hosted else conditional)
            if is_hosted:
                changes += [(f'(_writeRoom : ∀ a ∈ {stores} s',
                             f'(_writeRoom : ∀ a ∈ ({stores} s).take 1')]
                if name == 'Enter':
                    changes += [('(_readRoom : ∀ a ∈ entryReads s, a.toNat+8',
                                 '(_readRoom : ∀ a ∈ entryReads s, a.toNat+7')]
            else:
                changes += [(f'(_writable : ∀ a ∈ {stores} s, ∀ j < 8',
                             f'(_writable : ∀ a ∈ {stores} s, ∀ j < 7'),
                            (f'(_separate : ∀ a ∈ {stores} s',
                             f'(_separate : ∀ a ∈ ({stores} s).take 1')]
                if name == 'Enter':
                    changes += [('(_readable : ∀ a ∈ entryReads s, ∀ j < 8',
                                 '(_readable : ∀ a ∈ entryReads s, ∀ j < 7')]
            check_statement(['lake', 'env', 'lean', '-DwarningAsError=true'], env,
                            f'SailCall{name}{suffix}Claims', changes, cwd=work)


if __name__ == "__main__":
    main()
