# SPDX-License-Identifier: Apache-2.0
"""Check native decoding and argument execution with the pinned processor model."""

import argparse
import os
from pathlib import Path
import subprocess
import tempfile

from lean_bytes import lean_bytes
from lean_proof import argument_cases, check_assumptions
from replay import check_exported


ROOT = Path(__file__).resolve().parents[1]
THEOREMS = ["argumentsDecoded", "relocationDecoded", "ProcessorRun.run_loaded", "ProcessorArguments.result"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--model", type=Path, required=True, help="note 000015's lean directory")
    parser.add_argument("--replay", type=Path, help="Lean 4.34-compatible lean4export executable")
    args = parser.parse_args()
    version = subprocess.check_output(["lean", "--version"], text=True)
    if not version.startswith("Lean (version 4.34.1,"):
        raise SystemExit(f"Expected Lean 4.34.1, got {version.strip()}")
    model = args.model.resolve()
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
        (work / "Processor.lean").write_text(source.replace("-- INPUTS\n", "\n".join(literals) + "\n"))
        (work / "ProcessorRun.lean").write_text((ROOT / "tests/ProcessorRun.lean").read_text())
        arguments = (ROOT / "tests/ProcessorArguments.lean").read_text()
        if arguments.count("-- ARGUMENT SPECIFICATION\n") != 1:
            raise ValueError("Missing or duplicate argument specification marker")
        (work / "ProcessorArguments.lean").write_text(
            arguments.replace("-- ARGUMENT SPECIFICATION", argument_cases()))
        env = {**os.environ, "LEAN_PATH": os.pathsep.join([tmp, str(model / ".lake/build/lib/lean")])}
        lean = ["lean", "-DwarningAsError=true", f"--root={work}"]
        for module, claims in [("Processor", ["relocationDecoded", "argumentsDecoded"]),
                               ("ProcessorRun", ["ProcessorRun.run_loaded"]),
                               ("ProcessorArguments", ["ProcessorArguments.result"])]:
            checked = subprocess.run([*lean, "-o", work / f"{module}.olean", work / f"{module}.lean"],
                                     env=env, text=True, stdout=subprocess.PIPE, check=True)
            print(checked.stdout, end="")
            check_assumptions(claims, checked.stdout)
        check_claims(lean, env)
        if args.replay:
            export = work / "processor.ndjson"
            with export.open("wb") as stream:
                subprocess.run([args.replay.resolve(), "ProcessorArguments", "--", *THEOREMS],
                               env=env, stdout=stream, check=True)
            check_exported(export, THEOREMS)
            subprocess.run(["con-leche", "--verified", "--jobs=2", export], check=True)


def check_claims(lean, env):
    source = (ROOT / "tests/ProcessorClaims.lean").read_text()
    subprocess.run([*lean, "--stdin"], env=env, input=source, text=True, check=True)
    for before, after in [
        ("(_params :", "(_same : ts.length = xs.length) (_params :"),
        ("out.mem = s.mem", "True"),
        ("s.mem.word (s.reg 4) 8 0", "s.mem.word (s.reg 4) 4 0"),
        ("s.reg 4 + 8", "s.reg 4 + 16"),
        ("∀ e ∈ es, e.isStore = false", "True"),
        ("Observer.standard", "[]"),
        ("RuntimeArguments.accepts (ts.map BitVec.toNat)", "RuntimeArguments.accepts []"),
    ]:
        if source.count(before) != 1:
            raise ValueError(f"Stale processor claim mutation: {before}")
        changed = subprocess.run([*lean, "--stdin"], env=env, input=source.replace(before, after),
                                 text=True, capture_output=True)
        if changed.returncode != 1 or "error: Type mismatch" not in changed.stdout:
            raise ValueError(f"Expected type mismatch for {after}: {changed.stdout} {changed.stderr}")
        print(f"Rejected processor claim change: {before} -> {after}", flush=True)


if __name__ == "__main__":
    main()
