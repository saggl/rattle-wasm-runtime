# SPDX-License-Identifier: Apache-2.0
"""Check native decoding and execution with the pinned processor model."""

import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

from lean_bytes import lean_bytes
from lean_proof import argument_cases, check_assumptions
from replay import check_exported


ROOT = Path(__file__).resolve().parents[1]
MODEL_REV = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
THEOREMS = ["argumentsDecoded", "relocationDecoded", "ProcessorRun.run_loaded",
            "ProcessorArguments.result", "ProcessorRelocate.result"]


def coverage():
    """Check every literal code list also consumed by the native ELF tests."""
    inputs = {}
    for path in sorted((ROOT / "lean").glob("*.lean")):
        source = path.read_text()
        for name in re.findall(r"^def (\w+) : List Nat :=", source, re.MULTILINE):
            if re.fullmatch(r"code\d*|\w*Code|caller", name):
                key = f"{path.stem}.{name}"
                if key in inputs:
                    raise ValueError(f"Ambiguous native code definition: {key}")
                inputs[key] = lean_bytes(source, name)
    cases, claims, seen = [], [], set()
    for line in (ROOT / "tests/processor_coverage.tsv").read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        name, size, offset, count, reason = line.split()
        if name in seen or name not in inputs or reason not in {"complete", "decode"}:
            raise ValueError(f"Invalid or duplicate processor coverage record: {line}")
        data = inputs[name]
        size, offset, count = map(int, (size, offset, count))
        if size != len(data) or not 0 <= count <= offset <= size or (reason == "complete") != (offset == size):
            raise ValueError(f"Stale processor coverage record: {line}")
        seen.add(name)
        label = name.replace(".", "_")
        cases.append(f"def {label} : List Byte := [{', '.join(map(str, data))}].map (BitVec.ofNat 8)\n"
                     f"theorem checked_{label} : scan {label}.length {label} = "
                     f"({offset}, {count}, .{reason}) := by decide +kernel\n"
                     f"#print axioms checked_{label}\n")
        claims.append(f"ProcessorCoverage.checked_{label}")
    if seen != inputs.keys():
        raise ValueError(f"Missing processor coverage records: {sorted(inputs.keys() - seen)}")
    source = (ROOT / "tests/ProcessorCoverage.lean").read_text()
    if source.count("-- CASES\n") != 1:
        raise ValueError("Missing or duplicate coverage marker")
    return source.replace("-- CASES\n", "\n".join(cases)), claims


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--model", type=Path, required=True, help="note 000015's lean directory")
    parser.add_argument("--replay", type=Path, help="Lean 4.34-compatible lean4export executable")
    args = parser.parse_args()
    version = subprocess.check_output(["lean", "--version"], text=True)
    if not version.startswith("Lean (version 4.34.1,"):
        raise SystemExit(f"Expected Lean 4.34.1, got {version.strip()}")
    model = args.model.resolve()
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=model, text=True).strip()
    if revision != MODEL_REV:
        raise ValueError(f"Expected processor-model revision {MODEL_REV}, got {revision}")
    status = subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=normal", "--", "."],
                                     cwd=model.parent, text=True)
    if status:
        raise ValueError(f"Processor note has local source changes:\n{status}")
    subprocess.run(["lake", "build", "+Isa.LinkSound:olean", "+Isa.AbiLemmas:olean"], cwd=model, check=True)
    literals = []
    for module, name in [("Arguments", "arguments"), ("Relocate", "relocation")]:
        data = lean_bytes((ROOT / f"lean/{module}.lean").read_text(), "code")
        literals.append(f"def {name} : List Nat := [{', '.join(map(str, data))}]")
    source = (ROOT / "tests/Processor.lean").read_text()
    if source.count("-- INPUTS\n") != 1:
        raise ValueError("Missing or duplicate processor input marker")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        inventory, coverage_claims = coverage()
        theorems = [*THEOREMS, *coverage_claims]
        (work / "ProcessorCoverage.lean").write_text(inventory)
        (work / "Processor.lean").write_text(source.replace("-- INPUTS\n", "\n".join(literals) + "\n"))
        for module in ["ProcessorRun", "ProcessorMemory", "ProcessorRelocate"]:
            (work / f"{module}.lean").write_text((ROOT / f"tests/{module}.lean").read_text())
        (work / "Relocate.lean").write_text((ROOT / "lean/Relocate.lean").read_text())
        (work / "ProcessorSuite.lean").write_text(
            "import ProcessorArguments\nimport ProcessorRelocate\nimport ProcessorCoverage\n")
        arguments = (ROOT / "tests/ProcessorArguments.lean").read_text()
        if arguments.count("-- ARGUMENT SPECIFICATION\n") != 1:
            raise ValueError("Missing or duplicate argument specification marker")
        (work / "ProcessorArguments.lean").write_text(
            arguments.replace("-- ARGUMENT SPECIFICATION", argument_cases()))
        env = {**os.environ, "LEAN_PATH": os.pathsep.join([tmp, str(model / ".lake/build/lib/lean")])}
        lean = ["lean", "-DwarningAsError=true", f"--root={work}"]
        # Recheck the unchanged 4.15 specification with 4.34. Only deprecated
        # tactic aliases in that source are exempt from the warning check.
        subprocess.run([*lean, "-Dlinter.deprecated=false", "-o", work / "Relocate.olean",
                        work / "Relocate.lean"], env=env, check=True)
        for module, claims in [("Processor", ["relocationDecoded", "argumentsDecoded"]),
                               ("ProcessorRun", ["ProcessorRun.run_loaded"]),
                               ("ProcessorArguments", ["ProcessorArguments.result"]),
                               ("ProcessorMemory", []),
                               ("ProcessorRelocate", ["ProcessorRelocate.result"]),
                               ("ProcessorCoverage", coverage_claims),
                               ("ProcessorSuite", [])]:
            checked = subprocess.run([*lean, "-o", work / f"{module}.olean", work / f"{module}.lean"],
                                     env=env, text=True, stdout=subprocess.PIPE, check=True)
            print(checked.stdout, end="")
            check_assumptions(claims, checked.stdout)
        check_claims(lean, env)
        if args.replay:
            export = work / "processor.ndjson"
            with export.open("wb") as stream:
                subprocess.run([args.replay.resolve(), "ProcessorSuite", "--", *theorems],
                               env=env, stdout=stream, check=True)
            check_exported(export, theorems)
            subprocess.run(["con-leche", "--verified", "--jobs=2", export], check=True)


def check_claims(lean, env):
    check_statement(lean, env, "ProcessorClaims", [
        ("(_params :", "(_same : ts.length = xs.length) (_params :"),
        ("out.mem = s.mem", "True"),
        ("s.mem.word (s.reg 4) 8 0", "s.mem.word (s.reg 4) 4 0"),
        ("s.reg 4 + 8", "s.reg 4 + 16"),
        ("∀ e ∈ es, e.isStore = false", "True"),
        ("Observer.standard", "[]"),
        ("RuntimeArguments.accepts (ts.map BitVec.toNat)", "RuntimeArguments.accepts []"),
    ])
    check_statement(lean, env, "ProcessorRelocateClaims", [
        ("(_valid :", "(_fixed : base = 0) (_valid :"),
        ("24 * rows.length", "16 * rows.length"),
        ("rows a.toNat", "rows.reverse a.toNat"),
        ("out.mem a = s.mem a", "True"),
        ("[2,4,5,8,9,10,11,12,13,14,15]", "[2,4,5,8,9,10,11,12,13,14]"),
        ("out.reg 6 = BitVec.ofNat 64 (base+Relocate.stop)", "out.reg 6 = BitVec.ofNat 64 Relocate.stop"),
        ("+ 55 ∧", "+ 50 ∧"),
        ("e.addr.toNat + e.size ≤ base+hi", "e.addr.toNat ≤ base+hi"),
        ("Observer.standard", "[]"),
    ])

    check_statement(lean, env, "ProcessorCoverageClaims", [
        ("(93, 32, .complete)", "(92, 32, .complete)"),
        ("(93, 32, .complete)", "(93, 31, .complete)"),
        ("(93, 32, .complete)", "(93, 32, .decode)"),
        ("(4, 1, .decode)", "(4, 1, .complete)"),
    ])


def check_statement(lean, env, module, mutations):
    source = (ROOT / f"tests/{module}.lean").read_text()
    subprocess.run([*lean, "--stdin"], env=env, input=source, text=True, check=True)
    for before, after in mutations:
        if source.count(before) != 1:
            raise ValueError(f"Stale processor claim mutation: {before}")
        changed = subprocess.run([*lean, "--stdin"], env=env, input=source.replace(before, after),
                                 text=True, capture_output=True)
        if changed.returncode != 1 or "error: Type mismatch" not in changed.stdout:
            raise ValueError(f"Expected type mismatch for {after}: {changed.stdout} {changed.stderr}")
        print(f"Rejected processor claim change: {before} -> {after}", flush=True)


if __name__ == "__main__":
    main()
