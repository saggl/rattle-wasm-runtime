# SPDX-License-Identifier: Apache-2.0
"""Check Lean's i32 and i64 theorems against the current AnTT equations."""
from pathlib import Path
import re
import subprocess

from wasmcert_proof import equations


root = Path(__file__).resolve().parents[1]


def definitions():
    integer = root / "specs/Integer.antt"
    rules = equations(integer, "abbrev negate :", "abbrev pub shift :")
    rules += equations(integer, "abbrev pub arithmetic :", "abbrev pub unary_integer :")
    rules += equations(integer, "abbrev pub binary_integer :")
    result = []
    for rule in rules:
        lhs, rhs = rule.split(" =", 1)
        name, args = lhs.split(" ", 1)
        rhs = re.sub(r"let (\w+) =", r"let \1 :=", rhs).replace(" in\n", "\n")
        rhs = rhs.replace("Some", "some").replace("None", "none")
        rhs = rhs.replace("(arithmetic ", "(arithmetic shift ")
        ty = "Nat" if name == "negate" else "Option Nat"
        result.append(f"def {name} ({args} : Nat) : {ty} :={rhs}")
    return "\n\n".join(result)


def main():
    directory = root / "lean"
    source = (directory / "Integer.lean").read_text()
    if definitions() not in source:
        raise ValueError("Update Integer.lean from specs/Integer.antt")
    subprocess.run(["lean", "-DwarningAsError=true", "Integer.lean"], cwd=directory, check=True)


if __name__ == "__main__":
    main()
