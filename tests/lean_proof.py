# SPDX-License-Identifier: Apache-2.0
"""Check Lean's arithmetic, execution and command theorems against the current AnTT equations."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

from wasmcert_proof import command_equations, equations, integer_equations, prepared_equations, trace_equations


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
    signatures = {
        "Octets": "List Nat → Prop",
        "Supplied": "Provider → Prop",
        "All": "{α : Type} → (α → Prop) → List α → Prop",
        "Sources": "Providers → Prop",
        "Words": "List Nat → Prop",
        "Arguments": "Option (List Nat) → Prop",
        "Inputs": "List Request → Prop",
        "Prepared": "Providers → List Nat → List Request → Prop",
        "command": "Report → Reply",
    }
    result = []
    previous = None
    for rule in prepared_equations() + command_equations():
        lhs, rhs = rule.split(" = ", 1)
        name, args = lhs.split(" ", 1)
        if name != previous:
            if result:
                result.append("")
            result.append(f"def {name} : {signatures[name]}")
            previous = name
        if name == "All":
            args = "_, " + args.replace("good []", "_, []").replace("good (x ∷ xs)", "good, x :: xs")
        if name == "Prepared":
            args = args.replace(" ", ", ")
        args = args.replace("None", "none").replace("Some", "some")
        rhs = rhs.replace("Unit {0}", "True").replace("⊤", "True").replace(" × ", " ∧ ")
        rhs = rhs.replace("(i : ℕ) →", "∀ i,").replace("λ item.", "fun item =>")
        rhs = rhs.replace("Supplied item.1", "Supplied item.2").replace("Arguments item.1", "Arguments item.2.1")
        result.append(f"  | {args} => {rhs}")
    return "\n".join(result)


def machine_definitions():
    rules = equations(root / "proofs/Machine.antt", "abbrev pub evaluate :", "abbrev pub Derives :")
    rules += trace_equations()
    signatures = {
        "evaluate": "Nat → List Instance → Frame → List Frame → Store → Outcome Store Fault × Nat",
        "final_store": "Outcome Store Fault → Store",
        "Derives": "List Instance → Frame → List Frame → Store → Outcome Store Fault → List Store → Prop",
        "Prefix": "List Instance → Frame → List Frame → Store → Nat → Store → Prop",
        "Witness": "List Instance → Frame → List Frame → Store → Nat → Outcome Store Fault × Nat → Prop",
    }
    result = []
    previous = None
    for rule in rules:
        lhs, rhs = rule.split(" =", 1)
        name, args = lhs.split(" ", 1)
        if name != previous:
            if result:
                result.append("")
            result.append(f"def {name} : {signatures[name]}")
            previous = name
        if name != "final_store":
            patterns = re.findall(r"\([^()]*\)|\w+|\[\]", args)
            if " ".join(patterns) != args:
                raise ValueError(f"Unknown machine pattern: {args}")
            # Lean requires wildcards for the ignored arguments of the two base cases.
            if lhs == "Derives all f prev s result []":
                patterns = ["_"] * 5 + ["[]"]
            elif lhs == "Prefix all f prev s zero stop":
                patterns[:3] = ["_"] * 3
            args = ", ".join(patterns).replace("zero", "0").replace("suc ", "Nat.succ ").replace("∷", "::")
        rhs = rhs.replace("elim (", "match (").replace(") [\n        Done", ") with\n      | Done")
        rhs = rhs.removesuffix("\n    ]").replace("↦", "=>").replace("⊥", "False")
        rhs = rhs.replace("(states : List Store) ×", "∃ states : List Store,")
        rhs = rhs.replace("(stop : Store) ×", "∃ stop : Store,")
        rhs = rhs.replace(" ≡ ", " = ").replace(" × ", " ∧ ").replace(" ⊎", " ∨")
        rhs = rhs.replace("out.1", "out.2").replace("out.0", "out.1")
        if name == "Witness":
            rhs = rhs.replace("Derives all", "Derives step_once all").replace("Prefix all", "Prefix step_once all")
        result.append(f"  | {args} =>{rhs}")
    return "\n".join(result)


def check(name, expected, spec, *options):
    directory = root / "lean"
    source = (directory / name).read_text()
    _, body = source.split("-- Begin AnTT equations\n")
    body, _ = body.split("\n-- End AnTT equations")
    if body != expected:
        raise ValueError(f"Update {name} from {spec}")
    subprocess.run(["lean", "-DwarningAsError=true", *options, name], cwd=directory, check=True)


def main():
    with tempfile.TemporaryDirectory() as tmp:
        check("Integer.lean", definitions(), "specs/Integer.antt", "-o", str(Path(tmp) / "Integer.olean"))
        env = {**os.environ, "LEAN_PATH": tmp}
        for name in ("Native", "Dispatch"):
            subprocess.run(["lean", "-DwarningAsError=true", "-o", str(Path(tmp) / f"{name}.olean"),
                            f"{name}.lean"], cwd=root / "lean", env=env, check=True)
    check("Command.lean", command_cases(), "specs/Lib.antt")
    check("Machine.lean", machine_definitions(), "proofs/Machine.antt")


if __name__ == "__main__":
    main()
