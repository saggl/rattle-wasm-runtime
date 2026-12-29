# SPDX-License-Identifier: Apache-2.0
"""Check Lean's arithmetic, execution and command theorems against the current AnTT equations."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

from wasmcert_proof import (address_equations, argument_equations, batch_equations, command_equations,
                            constant_equations, cycle_equations, equations, execution_equations,
                            export_equations, index_equations, instruction_equations, integer_equations,
                            invoke_equations, load_equations, lookup_equations,
                            prepared_equations, provider_equations, read_equations, request_id_equations,
                            result_type_equations, run_equations, size_equations, store_equations,
                            tick_equations, trace_equations, write_equations)


root = Path(__file__).resolve().parents[1]


def definitions():
    constants = ["def constant_bits : List Nat → Nat"]
    for rule in constant_equations():
        lhs, rhs = rule.split(" =", 1)
        pattern = lhs.removeprefix("constant_bits ").replace("∷", "::")
        constants.append(f"  | {pattern} =>{rhs}")
    result = ["\n".join(constants)]
    for rule in integer_equations():
        lhs, rhs = rule.split(" =", 1)
        name, args = lhs.split(" ", 1)
        rhs = re.sub(r"let (\w+) =", r"let \1 :=", rhs).replace(" in\n", "\n")
        rhs = rhs.replace("Some", "some").replace("None", "none")
        ty = {"negate": "Nat", "shift": "Nat", "count_bits": "Nat", "compare": "Bool"}.get(name, "Option Nat")
        result.append(f"def {name} ({args} : Nat) : {ty} :={rhs}")
    return "\n\n".join(result)


def load_definitions():
    read, = read_equations()
    lhs, rhs = read.split(" =", 1)
    if lhs != "read_byte pages addr":
        raise ValueError(f"Unknown byte read: {lhs}")
    result = [f"def read_byte (pages : List (List Nat)) (addr : Nat) : Nat :={rhs}",
              "", "def load_bytes : Nat → List (List Nat) → Nat → Bool → Option Nat"]
    for rule in load_equations():
        lhs, rhs = rule.split(" =", 1)
        args = lhs.removeprefix("load_bytes ").replace("zero", "0").replace("(suc n)", "n+1")
        rhs = rhs.replace("let b =", "let b :=").replace(" in\n", "\n")
        rhs = rhs.replace("Some", "some").replace("None", "none").replace("↦", "=>")
        rhs = rhs.replace("elim (", "match (").replace(") [\n", ") with\n").replace("]))", "))")
        result.append(f"  | {args.replace(' ', ', ')} =>{rhs}")
    return "\n".join(result)


def store_definitions():
    pad, put, *writes = store_equations()
    if not pad.startswith("pad xs n d =") or not put.startswith("put pages addr byte ="):
        raise ValueError("Unexpected page update equations")
    pad = pad.replace("pad xs n d =", "def pad (xs : List α) (n : Nat) (d : α) : List α :=")
    put = put.replace("put pages addr byte =", "def put (pages : Pages) (addr byte : Nat) : Pages :=")
    put = re.sub(r"let (\w+) =", r"let \1 :=", put).replace(" in\n", "\n")
    result = [pad, "", put]
    signatures = {"write_bytes": "Pages → Nat → List Nat → Pages", "commit": "Pages → List (Nat × List Nat) → Pages"}
    for rule in writes:
        lhs, rhs = rule.split(" =", 1)
        name, args = lhs.split(" ", 1)
        if args.endswith("[]"):
            result.extend(["", f"def {name} : {signatures[name]}"])
        args = args.replace("pages ", "pages, ").replace("addr ", "addr, ").replace("_ ", "_, ").replace("∷", "::")
        rhs = rhs.replace("item.1", "item.2").replace("item.0", "item.1")
        result.append(f"  | {args} =>{rhs}")
    return "\n".join(result)


def argument_cases():
    result = ["def accepts : List Nat → List Nat → Bool"]
    for rule in argument_equations():
        lhs, rhs = rule.split(" =", 1)
        params, args = re.fullmatch(r"accepts (\[\]|\(.*?\)) (.+)", lhs).groups()
        result.append(f"  | {params}, {args} =>{rhs}".replace("∷", "::"))
    return "\n".join(result)


def output_definition():
    rule, = write_equations()
    lhs, rhs = rule.split(" =", 1)
    if lhs != "write_byte store value":
        raise ValueError(f"Unknown byte write: {lhs}")
    rhs = rhs.replace("elim store.output [", "match store.output with").replace("\n      ])", "\n      )")
    rhs = rhs.replace("None", "none").replace("Some", "some").replace("↦", "=>")
    return "def write_byte (store : Store) (value : Nat) : Result Store (Fault × Store) :=" + rhs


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
        "ReportFits": "Report → Prop",
        "command": "Report → Reply",
    }
    result = []
    previous = None
    for rule in prepared_equations() + command_equations():
        lhs, rhs = rule.split(" =", 1)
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
        result.append(f"  | {args} =>{rhs}")
    return "\n".join(result)


def lookup_cases():
    clauses = ["def provider : List I → List Nat → List I → Option Nat"]
    for rule in lookup_equations():
        lhs, rhs = rule.split(" =", 1)
        args = lhs.removeprefix("provider ").split(" ", 2)
        args[2] = args[2].replace("(m ∷ rest)", "m :: rest")
        rhs = rhs.replace("None", "none").replace("Some", "some").replace("∷", "::")
        clauses.append(f"  | {', '.join(args)} =>{rhs.replace('m.name', '(keyOf m)')}")
    return "\n".join(clauses)


def request_ids():
    clauses = ["def request_id : List I → Nat → Bool → Option (List Nat) → Option Nat"]
    for rule in request_id_equations():
        lhs, rhs = rule.split(" =", 1)
        args = lhs.removeprefix("request_id ").split(" ", 3)
        rhs = rhs.replace("elim (provider ", "match (Lookup.provider keyOf ").replace("name.now", "name")
        rhs = rhs.replace(") [\n", ") with\n").removesuffix("\n    ]")
        rhs = rhs.replace("↦", "=>").replace("(ltb ", "(Integer.ltb ")
        clause = f"  | {', '.join(args)} =>{rhs}"
        clauses.append(clause.replace("Some", "some").replace("None", "none"))
    return "\n".join(clauses)


def exports():
    clauses = ["def exported : List Item → List Nat → Nat → Option Nat"]
    for rule in export_equations():
        lhs, rhs = rule.split(" =", 1)
        items, name, kind = lhs.removeprefix("exported ").rsplit(" ", 2)
        rhs = rhs.replace("item.2", "item.2.2").replace("item.1", "item.2.1").replace("item.0", "item.1")
        rhs = rhs.replace("Some", "some").replace("None", "none")
        clauses.append(f"  | {items.replace('∷', '::')}, {name}, {kind} =>{rhs}")
    return "\n".join(clauses)


def batch():
    signatures = {
        "at_index": "def at_index (xs : List α) (i : Nat) : Option α",
        "func_addr": "def func_addr (id : Nat) (funcs : List Address) (i : Nat) : Address",
        "read_global": "def read_global (refs : List GlobalRef) (values : List Nat) (index : Nat) : Option Nat",
    }
    result = []
    for rule in index_equations() + address_equations() + batch_equations():
        lhs, rhs = rule.split(" =", 1)
        name = lhs.split()[0]
        if name != "requests":
            if result:
                result.append("")
            result.append(signatures[name] + " :=")
        else:
            if lhs.endswith("[]"):
                result.extend(["", "def requests (run : Run I S) : List (Instance I) → Nat → Bool → Store S →",
                               "    Invoke.Fuel → Nat → List Nat → List Command.Request → Report"])
            patterns = lhs.removeprefix("requests ").split(" ", 7)
            result.append(f"  | {', '.join(patterns).replace('∷', '::')} =>")
        rhs = rhs.replace("get_elem? xs i", "xs[i]?").replace("g.0", "g.1")
        rhs = rhs.replace("item.2", "item.2.2").replace("item.1", "item.2.1").replace("item.0.now", "item.1")
        rhs = rhs.replace("budget.1", "budget.2").replace("request_id ", "Request.request_id Instance.name ")
        rhs = rhs.replace("requests instances", "requests run instances").replace("exported ", "Export.exported ")
        rhs = rhs.replace("let response : Response =", "let response : Response :=")
        rhs = rhs.replace("let (outcome, left) =", "let (outcome, left) :=").replace(" in\n", "\n")
        rhs = rhs.replace("] in Ok", "Ok").replace("elim ", "match ").replace(" [\n", " with\n")
        rhs = rhs.replace(" [ Some", " with | Some").replace(" [ None", " with | None")
        rhs = rhs.replace(" ] ])", " ])").removesuffix(" ]")
        rhs = re.sub(r"^ +\]\n?", "", rhs, flags=re.M).rstrip()
        rhs = rhs.replace("None", "none").replace("Some", "some").replace("↦", "=>")
        result[-1] += rhs
    return "\n".join(result)


def entries():
    parts = []
    groups = [
        ("result_type", "def result_type : List Nat → Nat", result_type_equations()),
        ("execution", "def execution : Nat → List Instance → State S → Outcome S × Nat",
         execution_equations()),
        ("code_size", "def code_size : Implementation → Nat → Option Nat", size_equations()),
        ("run", "def run (instances : List Instance) (index : Address) (args : List Nat)\n"
                "    (store : Batch.Store S) (budget : Invoke.Fuel) : Outcome S × Invoke.Fuel :=", run_equations()),
    ]
    for name, signature, rules in groups:
        clauses = [signature]
        for rule in rules:
            lhs, rhs = rule.split(" =", 1)
            if name != "run":
                args = lhs.removeprefix(name + " ").replace("∷", "::").replace("(t :: ts)", "(t :: _)")
                if name == "execution":
                    args = args.replace("zero _ machine", "0, _, machine").replace(
                        "(suc fuel) instances machine", "fuel+1, instances, machine")
                elif name == "code_size":
                    args = ", ".join(args.rsplit(" ", 1))
                clauses.append(f"  | {args} =>")
            elif lhs != "run instances index args store budget":
                raise ValueError(f"Unknown run equation: {lhs}")
            rhs = rhs.replace("machine.2", "machine.2.2").replace("body.1", "body.2")
            for var in ("budget", "index", "step"):
                rhs = rhs.replace(var + ".1", var + ".2").replace(var + ".0", var + ".1")
            rhs = rhs.replace("m.funcs", "m.other.funcs").replace("m.code", "m.other.code")
            rhs = rhs.replace("execution limit", "execution cycle limit").replace("Some", "some").replace("None", "none")
            rhs = rhs.replace("elim ", "match ").replace(" [\n", " with\n").replace("↦", "=>")
            rhs = rhs.replace("Outcome × Fuel", "Outcome S × Invoke.Fuel").replace(" : Invocation", " : Frame")
            rhs = rhs.replace(" : Machine", " : State S").replace(" : ℕ", " : Nat")
            rhs = re.sub(r"let (.*?) =", r"let \1 :=", rhs).replace(" in\n", "\n")
            rhs = re.sub(r"^ +\]\n?", "", rhs, flags=re.M).rstrip()
            clauses[-1] += rhs
        parts.append("\n".join(clauses))
    return "\n\n".join(parts)


def leb_rules():
    specs = root / "specs/Lib.antt"
    rules = equations(specs, "abbrev extend :", "abbrev pub Fits :")
    rules += equations(specs, "abbrev pub read_u32 :", "abbrev pub byte_vector :")
    patterns = [
        ("extend _ None", "def extend : Nat → Option (Nat × Nat) → Option (Nat × Nat)\n  | _, none =>"),
        ("extend byte (Some (high, size))", "  | byte, some (high, size) =>"),
        ("unsigned _ []", "\ndef unsigned : Nat → List Nat → Option (Nat × Nat)\n  | _, [] =>"),
        ("unsigned limit (byte ∷ rest)", "  | limit, byte :: rest =>"),
        ("u32_prefix", "\ndef u32_prefix : List Nat → Option (Nat × Nat) :="),
        ("read_u32 input", "\ndef read_u32 (input : List Nat) : Option (Nat × List Nat) :="),
    ]
    result = []
    for (expected, signature), rule in zip(patterns, rules, strict=True):
        lhs, rhs = rule.split(" =", 1)
        if lhs != expected:
            raise ValueError(f"Unknown LEB128 equation: {lhs}")
        rhs = rhs.replace("elim ", "match ").replace(" [\n", " with\n").removesuffix("\n    ]")
        result.append(signature + rhs.replace("↦", "=>").replace("Some", "some").replace("None", "none"))
    return "\n".join(result)


def cycle_rules():
    groups = [
        ("finish_values values store",
         "def finish_values (values : List Nat) (store : Store) : Transition :="),
        ("resume values callers store",
         "def resume (values : List Nat) (callers : List Frame) (store : Store) : Transition :="),
        ("cycle instances (active, callers, store)",
         "def cycle (call_instruction : Instruction) (instances : List Instance) : State → Transition\n"
         "  | (active, callers, store) =>"),
    ]
    return frame_rules(groups, cycle_equations())


def frame_rules(groups, rules):
    # A six-field invocation is a right-nested tuple in Lean.
    fields = [".1", ".2.1", ".2.2.1", ".2.2.2.1", ".2.2.2.2.1", ".2.2.2.2.2"]
    result = []
    for (expected, signature), rule in zip(groups, rules, strict=True):
        name = expected.split()[0]
        lhs, rhs = rule.split(" =", 1)
        if lhs != expected:
            raise ValueError(f"Unknown {name} equation: {lhs}")
        rhs = re.sub(r"\b(active|caller)\.(\d)(?:\.(\d))?",
                     lambda m: m[1] + fields[int(m[2])] + (f".{int(m[3])+1}" if m[3] else ""), rhs)
        rhs = rhs.replace("m.funcs", "m.other.funcs").replace("m.types", "m.other.types")
        rhs = rhs.replace("store.entries", "store.other.2")
        rhs = re.sub(r"\b(state|part|frame)\.(\d)", lambda m: m[1] + [".1", ".2.1", ".2.2"][int(m[2])], rhs)
        rhs = re.sub(r"\b(index|sig|addr|item|tab)\.(\d)", lambda m: m[1] + f".{int(m[2])+1}", rhs)
        rhs = rhs.replace("f.1.0", "f.2.1").replace("f.1.1", "f.2.2")
        rhs = rhs.replace("list_eq eqb", "list_eq").replace("lookup m.other.types", "get_elem? m.other.types")
        rhs = re.sub(r"\bat\b", "offset", rhs)
        rhs = rhs.replace("body.1", "body.2").replace("m.code", "m.other.code")
        rhs = rhs.replace(" : Invocation", " : Frame").replace("ℕ", "Nat")
        rhs = rhs.replace("elim ", "match ").replace(" [\n", " with\n").replace("↦", "=>")
        rhs = rhs.replace("Some", "some").replace("None", "none")
        rhs = re.sub(r"let (.*?) =", r"let \1 :=", rhs).replace(" in\n", "\n")
        rhs = re.sub(r"^( +)\]\)", r"\1)", rhs, flags=re.M)
        rhs = re.sub(r"^ +\]\n?", "", rhs, flags=re.M).rstrip()
        result.append(signature + rhs)
    return "\n\n".join(result)


def guest_rules():
    specs = root / "specs/Lib.antt"
    groups = [
        ("matches_function instances addr sig",
         "def matches_function (instances : List Instance) (addr : Address) (sig : List Nat × List Nat) : Bool :="),
        ("table_lookup [] _ _ found",
         "def table_lookup : List Segment → Nat → Nat → Option Address → Option Address\n  | [], _, _, found =>"),
        ("table_lookup (part ∷ rest) table index found", "  | part :: rest, table, index, found =>"),
        ("failed_step op", "def failed_step (op : Nat) : Command.Fault :="),
        ("call_enter instances caller callers store index",
         "def call_enter (instances : List Instance) (caller : Frame) (callers : List Frame)\n"
         "    (store : Store) (index : Address) : Transition :="),
        ("indirect instances m entries expected slot",
         "def indirect (instances : List Instance) (m : Instance) (entries : List Segment)\n"
         "    (expected slot : Nat) : Option Address :="),
        ("call_instruction instances m code (active, callers, store) item",
         "def call_instruction (tick : Tick) : Cycle.Instruction\n"
         "  | instances, m, code, (active, callers, store), item =>"),
    ]
    rules = equations(specs, "abbrev pub matches_function :", "abbrev pub within_limits :")
    rules += equations(specs, "abbrev pub table_lookup :", "abbrev pub indirect :")
    return frame_rules(groups, rules + instruction_equations()).replace("\n\n  | part", "\n  | part")


def tick_rules():
    groups = [
        ("tick_rule refs code next frame args item returns",
         "def tick_rule (rules : Rules) (refs : Batch.Bindings) (code : List Item) (next : Control)\n"
         "    (frame : Activation) (args : List Nat) (item : Item) (returns : Bool) :="),
        ("tick", "def tick :="),
    ]
    rules = frame_rules(groups, tick_equations())
    return rules.replace("(control code", "(rules.control code").replace("(advance refs", "(rules.advance refs")


def invocation():
    # Keep the abstract calls as parameters. Project RefValue names to
    # their bytes as in the Coq translation of the same three equations.
    clauses = ["def load_providers : World I S → Providers → Result (World I S) Fault"]
    for rule in provider_equations() + invoke_equations():
        lhs, rhs = rule.split(" =", 1)
        if lhs.startswith("load_providers "):
            args = lhs.removeprefix("load_providers world ").replace("(item ∷ rest)", "item :: rest")
            clauses.append(f"  | world, {args} =>")
        else:
            if lhs != "invoke providers input expect items budget pages":
                raise ValueError(f"Unknown invocation: {lhs}")
            clauses.extend(["", "def invoke (providers : Providers) (input : List Nat) (expect : Expect)",
                            "    (items : List Request) (budget : Option Nat) (pages : Nat) : Report :="])
        rhs = rhs.replace("let loaded : Result World Fault =", "let loaded : Result (World I S) Fault :=")
        rhs = rhs.replace("↦ let id =", "↦\n          let id :=").replace(" in\n", "\n")
        rhs = rhs.replace("(load_providers ", "(load_providers c ")
        rhs = rhs.replace("(provider ", "(Lookup.provider c.keyOf ")
        rhs = rhs.replace("item.1", "item.2").replace("item.0.now", "item.1").replace("world.0", "world.1")
        rhs = rhs.replace("elim expect [ Success ↦ false | _ ↦ true ]",
                          "match expect with | Success => false | _ => true")
        rhs = rhs.replace("elim ", "match ").replace(" [\n", " with\n")
        rhs = rhs.replace("Some _", "some _").replace("None", "none").replace("↦", "=>")
        rhs = re.sub(r"^ +\]\n?", "", rhs, flags=re.M).rstrip()
        rhs = re.sub(r"\b(instantiate|input_provider|output_provider|requests|empty_store)\b",
                     r"c.\1", rhs)
        clauses[-1] += rhs
    return "\n".join(clauses)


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


def check(name, expected, spec):
    source = (root / "lean" / name).read_text()
    _, body = source.split("-- Begin AnTT equations\n")
    body, _ = body.split("\n-- End AnTT equations")
    if body != expected:
        raise ValueError(f"Update {name} from {spec}")


def check_assumptions(theorems, report):
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    lines = report.strip().splitlines()
    if len(lines) != len(theorems):
        raise ValueError(f"Expected {len(theorems)} Lean assumption reports, got {len(lines)}")
    for theorem, line in zip(theorems, lines):
        if line == f"'{theorem}' does not depend on any axioms":
            continue
        prefix = f"'{theorem}' depends on axioms: ["
        if not line.startswith(prefix) or not line.endswith("]"):
            raise ValueError(f"Unexpected Lean report for {theorem}: {line}")
        extra = set(line[len(prefix):-1].split(", ")) - allowed
        if extra:
            raise ValueError(f"Unexpected Lean assumptions for {theorem}: {extra}")


def check_claims(lean, env):
    """Check the reviewed types, then require Lean to reject each altered type."""
    mutations = {
        "Claims": [
            ('(_params :', '(_same : ts.length = xs.length) (_params :'),
            ('r.1 + 8 ≤', 'r.1 + 7 ≤'),
            ('24 * rows.length', '16 * rows.length'),
            ('Fits 64 xs', 'Fits 32 xs'),
            ('command r = v ↔', 'command r = v →'),
            ('limit + 3712', 'limit + 3713'),
            ('(_user : rsp < 2^63)', '(_user : rsp ≤ 2^63)'),
            ('j.mode % 256 = modeByte j.expect', 'j.mode = modeByte j.expect'),
            ('j.sources.length*48', 'j.sources.length*40'),
            ('(_load : Installers', '(_extra : j.items = []) (_load : Installers'),
            ('(_start : installed rules h j rep (rsp-528))', '(_start : True)'),
            ('let rh := helpers h limit (rsp-528)', 'let rh := helpers h limit (rsp-520)'),
            ('j.conditions ∧', 'True ∧'),
            ('enter j.args = some (state,heap)', 'enter j.args = none'),
            ('some ⟨regs,v,ret,s⟩', 'some ⟨regs,v,ret+1,s⟩'),
            ('Wrapper.readReply heap regs = some reply ↔', 'Wrapper.readReply heap regs = some reply →'),
            ('j.sources j.input j.expect j.items j.budget j.pages',
             'j.sources j.input j.expect j.items j.budget 0'),
            ('j.sources j.input j.expect j.items j.budget j.pages',
             'j.sources j.input j.expect [] j.budget j.pages'),
            ('j.sources j.input j.expect j.items j.budget j.pages',
             'j.sources [] j.expect j.items j.budget j.pages'),
        ],
        "ExecutionClaims": [
            ('(_data : layout m base all)', '(_data : True)'),
            ('(_words : Arguments.words (Request.heap m) arg xs)', '(_words : True)'),
            ('arg+8*xs.length < 2^64', 'arg+4*xs.length < 2^64'),
            ('let choice := selected all i j (xs.map BitVec.toNat)',
             'let choice := selected all i j []'),
            ('inspect m base all.length i j arg xs.length',
             'inspect m base all.length j i arg xs.length'),
            ('= some choice ∧', '= some none ∧'),
            ('n+1 < 2^64', 'n < 2^64'),
            ('limit+352 ≤ sp', 'limit+351 ≤ sp'),
            ('(_user : sp < 2^63)', '(_user : sp ≤ 2^63)'),
            ('∀ m b s, l.active m b s →', '∀ m b s, True →'),
            ('call (sp-352) base all.length', 'call (sp-344) base all.length'),
            ('= some (after,out) ∧', '= some (m,out) ∧'),
            ('transition l after out (cycle all s)', 'transition l after out (cycle [] s)'),
            ('(_live : l.active m b s)', '(_live : True)'),
            ('run helper limit sp base all.length fuel m b',
             'run helper limit sp base all.length (fuel+1) m b'),
            ('agrees l e (execution cycle fuel all s)',
             'agrees l e (execution cycle (fuel+1) all s)'),
            ('limit+2736 ≤ k.rsp', 'limit+2735 ≤ k.rsp'),
            ('(_user : k.rsp < 2^63)', '(_user : k.rsp ≤ 2^63)'),
            ('∀ t s budget xs, valid p k t s budget xs →', '∀ t s budget xs, True →'),
            ('Run.layout t.mem k.frame.instances p.instances ∧', 'True ∧'),
            ('arg ≠ 0 →', 'True →'),
            ('arg + 8*vs.length < 2^64', 'arg + 4*vs.length < 2^64'),
            ('Arguments.words (Request.heap t.mem) arg vs →', 'True →'),
            ('Run.selected p.instances i j (vs.map BitVec.toNat)',
             'Run.selected p.instances i j []'),
            ('let rsp := k.rsp-288', 'let rsp := k.rsp-280'),
            ('Clone.fresh h.resize rsp t.mem arg vs.length keep ∧', 'True ∧'),
            ('b.ptr ≠ 0 →', 'True →'),
            ('Results.stored m b (vs.map BitVec.toNat)', 'Results.stored m b []'),
            ('→ keep m →', '→ True →'),
            ('Run.machine i j b ret t.ptr', 'Run.machine j i b ret t.ptr'),
            ('Run.initial (i,j) (vs.map BitVec.toNat) ret', 'Run.initial (i,j) [] ret'),
            ('restored p k t xs l ∧', 'True ∧'),
            ('rsp-352-640', 'rsp-352-632'),
            ('(_ok : valid p k t s budget xs)', '(_ok : True)'),
            ('(_pending : xs.length < p.items.length)', '(_pending : xs.length ≤ p.items.length)'),
            ('(_ready : Resolution.ready t.mem k.frame k.rsp t.ptr t.fuel addr args call)',
             '(_ready : True)'),
            ('Run.run (engine h limit) limit k.rsp t.mem call = some out',
             'Run.run (engine h limit) limit k.rsp t.mem call = none'),
            ('run rules p.instances addr args s budget', 'run rules p.instances addr [] s budget'),
        ],
        "MemoryClaims": [
            ('(_readable : slice mem ptr xs)', '(_readable : True)'),
            ('(_bounds : ptr + xs.length < 2^64)', '(_bounds : ptr + xs.length ≤ 2^64)'),
            ('limit + 32 * frames xs', 'limit + 31 * frames xs'),
            ('Integer.constant_bits (xs.map BitVec.toNat)', 'Integer.constant_bits []'),
            ('rbx, ret, s, accesses ptr xs', 'rbx, ret, s, []'),
            ('rbx, ret, s, accesses', '0, ret, s, accesses'),
            ('(_layout : Layout h base ps)', '(_layout : True)'),
            ('(_size : n < 2^32)', '(_size : n ≤ 2^32)'),
            ('(_budget : max 1 n ≤ fuel)', '(_budget : n ≤ fuel)'),
            ('limit + 48 * max 1 n', 'limit + 40 * max 1 n'),
            ('load_bytes n (contents ps) addr signed', 'load_bytes n (contents ps) addr false'),
            ('saved, ret, s, reads', 'saved, ret+1, s, reads'),
            ('∀ r ∈ reads, allowed base ps r', 'True'),
            ('(_source : Constant.slice mem ptr xs)', '(_source : True)'),
            ('(_valid : ptr + xs.length < 2^64)', '(_valid : ptr + xs.length ≤ 2^64)'),
            ('(_wrote :', '(_end : addr + xs.length < 2^32) (_wrote :'),
            ('some updated)', 'some ps)'),
            ('addr ≤ j ∧ j < 2^32', 'addr < j ∧ j < 2^32'),
            ('j < 2^32 then', 'j ≤ 2^32 then'),
            ('xs[j-addr]?', 'xs[j-addr+1]?'),
            ('.getD (Load.read_byte ps j)', '.getD 0'),
            ('else Load.read_byte ps j', 'else 0'),
            ('(_disjoint : apart src dst (8*count))', '(_disjoint : True)'),
            ('(_fits : 8*count < 2^64)', '(_fits : 8*count ≤ 2^64)'),
            ('i < count →', 'i ≤ count →'),
            ('(dst+8*i)', '(dst+4*i)'),
            ('(src+8*i)', '(src+4*i)'),
            ('Relocate.unchanged after m dst 0 (8*count)', 'True'),
            ('(_live : P m)', '(_live : True)'),
            ('limit+208 ≤ sp', 'limit+207 ≤ sp'),
            ('(_bound : src+8*xs.length < 2^64)', '(_bound : src+4*xs.length < 2^64)'),
            ('(_words : Arguments.words (Request.heap m) src xs)', '(_words : True)'),
            ('(_alloc : fresh resize sp m src xs.length P)', '(_alloc : True)'),
            ('(sp+64) (16,0,0)', '(sp+56) (16,0,0)'),
            ('b.ptr ≠ 0 ∧', 'True ∧'),
            ('Results.stored after b (xs.map BitVec.toNat)', 'Results.stored after b []'),
            ('∧ P after', '∧ True'),
        ],
    }
    for name, changes in mutations.items():
        path = root / f"lean/{name}.lean"
        subprocess.run([*lean, path], env=env, check=True)
        source = path.read_text()
        for before, after in changes:
            if source.count(before) != 1:
                raise ValueError(f"Stale claim mutation: {before}")
            changed = subprocess.run([*lean, "--stdin"], env=env, input=source.replace(before, after),
                                     text=True, capture_output=True)
            if changed.returncode != 1 or "error: type mismatch" not in changed.stdout:
                raise ValueError(f"Expected type mismatch for {after}: {changed.stdout} {changed.stderr}")
            print(f"Rejected claim change: {before} -> {after}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", type=Path, help="pinned lean4export executable")
    args = parser.parse_args()
    check("Integer.lean", definitions(), "specs/Integer.antt")
    check("Load.lean", load_definitions(), "specs/Linear.antt")
    check("Write.lean", store_definitions(), "specs/Linear.antt and specs/Lib.antt")
    check("Arguments.lean", argument_cases(), "specs/Lib.antt")
    check("Output.lean", output_definition(), "specs/Lib.antt")
    check("Command.lean", command_cases(), "specs/Lib.antt")
    check("Lookup.lean", lookup_cases(), "specs/Lib.antt")
    check("Invoke.lean", invocation(), "specs/Lib.antt")
    check("Request.lean", request_ids(), "specs/Lib.antt")
    check("Export.lean", exports(), "specs/Lib.antt")
    check("Batch.lean", batch(), "specs/Lib.antt")
    check("Entry.lean", entries(), "specs/Lib.antt")
    check("Cycle.lean", cycle_rules(), "specs/Lib.antt")
    check("Leb128.lean", leb_rules(), "specs/Lib.antt")
    check("Guest.lean", guest_rules(), "specs/Lib.antt")
    check("Tick.lean", tick_rules(), "specs/Lib.antt")
    check("Machine.lean", machine_definitions(), "proofs/Machine.antt")
    modules = {
        "Integer": "add sub mul divU remU divS remS bitAnd bitOr bitXor shl shrU shrS rotR rotL "
                   "i32 i64 compared relation32 relation64",
        "Relocate": "dwordFits wordFits wordAt wordBefore written result",
        "Native": "deterministic i32 i64",
        "Division": "result",
        "Unary": "result",
        "Arithmetic": "result",
        "Dispatch": "i32 i64 arithmetic32 arithmetic64 result",
        "Constant": "result within signed",
        "Load": "result within",
        "Write": "put_result result commit_result effect",
        "Arguments": "result within",
        "Command": "bounded prepared exact_result unique",
        "Output": "result within stored",
        "Wrapper": "representable result",
        "Compare": "sameWord mapped result",
        "Lookup": "first result",
        "Invoke": "report Visit.dispatch Visit.finished Visit.result returned result",
        "Transfer": "initialized result main disposed",
        "ProviderCall": "result",
        "Invocation": "prepared initialized reached result",
        "Request": "entered finished result arguments decoded item",
        "Export": "result item",
        "Batch": "indexed step",
        "Resolution": "function item",
        "RequestCode": "matched",
        "Results": "report written appended",
        "RequestLoop": "batch entered command",
        "Machine": "exact_result",
        "Entry": "trace remaining",
        "Evaluate": "tag steps result",
        "Clone": "effect result",
        "Run": "declared accepted checkedEntry entry limit saturation fits started",
        "Cycle": "dispatch",
        "CycleCode": "matched",
        "CycleDispatch": "selected",
        "ResumeCode": "matched",
        "Resume": "popped terminal result",
        "Leb128": "result",
        "InstructionCode": "matched",
        "Guest": "last resolved",
        "IndirectCode": "matched",
        "Signature": "result",
        "Indirect": "found matched result",
        "EnterCode": "matched",
        "Enter": "pushed reloaded restoredFlag initialized result",
        "TickCode": "matched",
        "Tick": "packed result",
        "Execute": "fault result",
        "OutputMemory": "effect",
        "Step": "result",
        "Execution": "result command",
    }
    with tempfile.TemporaryDirectory() as tmp:
        env = {**os.environ, "LEAN_PATH": tmp}
        lean = ["lean", "-DwarningAsError=true"]
        for name in modules:
            subprocess.run([*lean, "-o", str(Path(tmp) / f"{name}.olean"),
                            f"{name}.lean"], cwd=root / "lean", env=env, check=True)
        theorems = [f"{module}.{name}" for module, names in modules.items() for name in names.split()]
        (Path(tmp) / "Assumptions.lean").write_text(
            "".join(f"import {name}\n" for name in modules) +
            "".join(f"#print axioms {name}\n" for name in theorems))
        audit = subprocess.run([*lean, str(Path(tmp) / "Assumptions.lean")], cwd=root / "lean",
                               env=env, stdout=subprocess.PIPE, text=True)
        print(audit.stdout, end="")
        audit.check_returncode()
        check_assumptions(theorems, audit.stdout)
        check_claims(lean, env)
        if args.replay:
            from replay import replay
            replay(args.replay.resolve(), env, list(modules), theorems)


if __name__ == "__main__":
    main()
