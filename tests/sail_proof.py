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
from processor_proof import check_statement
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
    (work / "lakefile.toml").write_text("\n".join(config) + "\n")
    env = {**os.environ, "LEAN_NUM_THREADS": "2", "LEAN_STACK_SIZE_KB": "65520",
           "LAKE_ARTIFACT_CACHE": "false"}
    subprocess.run(["lake", "--no-cache", "build", "Compose", "SailX86"], cwd=work, env=env, check=True)
    claims = report(model, models, work, env, expected, bool(args.extension))
    if args.extension:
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
    if args.exporter:
        export = work / "sail-claims.ndjson"
        with export.open("wb") as stream:
            subprocess.run(["lake", "env", args.exporter.resolve(), "SailX86.Closing", "SailX86.Encodings", "--", *claims],
                           cwd=work, env=env, stdout=stream, check=True)
        check_exported(export, claims)
        subprocess.run(["con-leche", "--verified", "--jobs=2", export], check=True)
    if args.replay:
        modules = [f"{folder}.{p.stem}" for folder in ("Compose", "SailX86")
                   for p in sorted((work / folder).glob("*.lean"))]

        def replay(module):
            subprocess.run(["lake", "env", "leanchecker", module], cwd=work, env=env, check=True)
            print(f"Replayed {module}", flush=True)

        with ThreadPoolExecutor(max_workers=2) as pool:
            list(pool.map(replay, modules))
        print(f"Replayed all {len(modules)} Compose and SailX86 modules", flush=True)


if __name__ == "__main__":
    main()
