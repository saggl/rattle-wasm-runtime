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


REV = "a9d52cd52f439085d5bcb306a8c318cd258878e9"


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


def report(model, models, work, env):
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
    expected = (model.parent / "results/sail-report-x86.txt").read_text()
    if actual != expected:
        raise ValueError(f"Sail statement/axiom report differs; inspect {work / 'sail-report-x86.txt'}")
    print(f"Matched upstream statement and axiom report for {len(names)} theorems", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--model", type=Path, required=True, help="pinned processor note's lean directory")
    parser.add_argument("--models", type=Path, required=True, help="patched generated x86 and lean-sail directories")
    parser.add_argument("--work", type=Path, required=True, help="dedicated persistent build directory")
    parser.add_argument("--replay", action="store_true", help="also replay all Compose and SailX86 modules with leanchecker")
    args = parser.parse_args()
    model, models, work = (p.resolve() for p in (args.model, args.models, args.work))
    version = subprocess.check_output(["lean", "--version"], text=True)
    if not version.startswith("Lean (version 4.34.1,"):
        raise ValueError(f"Expected Lean 4.34.1, got {version.strip()}")
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=model, text=True).strip()
    if revision != REV:
        raise ValueError(f"Expected processor-model revision {REV}, got {revision}")
    status = subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=normal", "--", "."],
                                     cwd=model.parent, text=True)
    if status:
        raise ValueError(f"Processor note has local source changes:\n{status}")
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
    report(model, models, work, env)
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
