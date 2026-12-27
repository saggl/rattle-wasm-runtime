# SPDX-License-Identifier: Apache-2.0
"""Check Lean's integer and command theorems against the current AnTT equations."""
from pathlib import Path
import re
import subprocess

from wasmcert_proof import command_equations, integer_equations


root = Path(__file__).resolve().parents[1]


def definitions():
    result = []
    for rule in integer_equations():
        lhs, rhs = rule.split(" =", 1)
        name, args = lhs.split(" ", 1)
        rhs = re.sub(r"let (\w+) =", r"let \1 :=", rhs).replace(" in\n", "\n")
        rhs = rhs.replace("Some", "some").replace("None", "none")
        ty = {"negate": "Nat", "shift": "Nat", "compare": "Bool"}.get(name, "Option Nat")
        result.append(f"def {name} ({args} : Nat) : {ty} :={rhs}")
    return "\n\n".join(result)


def command_cases():
    return "\n".join("  | " + rule.removeprefix("command ").replace(" =", " =>", 1)
                     for rule in command_equations())


def check(name, expected, spec):
    directory = root / "lean"
    source = (directory / name).read_text()
    _, body = source.split("-- Begin AnTT equations\n")
    body, _ = body.split("\n-- End AnTT equations")
    if body != expected:
        raise ValueError(f"Update {name} from specs/{spec}")
    subprocess.run(["lean", "-DwarningAsError=true", name], cwd=directory, check=True)


def main():
    check("Integer.lean", definitions(), "Integer.antt")
    check("Command.lean", command_cases(), "Lib.antt")


if __name__ == "__main__":
    main()
