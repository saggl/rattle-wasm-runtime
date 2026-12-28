# SPDX-License-Identifier: Apache-2.0
"""Check the native byte lists against the pinned independent processor model."""

import argparse
import os
from pathlib import Path
import subprocess
import tempfile

from lean_bytes import lean_bytes
from lean_proof import check_assumptions
from replay import check_exported


ROOT = Path(__file__).resolve().parents[1]
THEOREMS = ["argumentsDecoded", "relocationDecoded"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--model", type=Path, required=True, help="note 000015's lean directory")
    parser.add_argument("--replay", type=Path, help="Lean 4.34-compatible lean4export executable")
    args = parser.parse_args()
    version = subprocess.check_output(["lean", "--version"], text=True)
    if not version.startswith("Lean (version 4.34.1,"):
        raise SystemExit(f"Expected Lean 4.34.1, got {version.strip()}")
    model = args.model.resolve()
    subprocess.run(["lake", "build", "+Isa.X86.Decode:olean", "+Isa.Sem:olean"], cwd=model, check=True)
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
        env = {**os.environ, "LEAN_PATH": os.pathsep.join([tmp, str(model / ".lake/build/lib/lean")])}
        checked = subprocess.run(["lean", "-DwarningAsError=true", f"--root={work}",
                                  "-o", work / "Processor.olean", work / "Processor.lean"],
                                 env=env, text=True, stdout=subprocess.PIPE, check=True)
        print(checked.stdout, end="")
        check_assumptions(["relocationDecoded", "argumentsDecoded"], checked.stdout)
        if args.replay:
            export = work / "processor.ndjson"
            with export.open("wb") as stream:
                subprocess.run([args.replay.resolve(), "Processor", "--", *THEOREMS],
                               env=env, stdout=stream, check=True)
            check_exported(export, THEOREMS)
            subprocess.run(["con-leche", "--verified", "--jobs=2", export], check=True)


if __name__ == "__main__":
    main()
