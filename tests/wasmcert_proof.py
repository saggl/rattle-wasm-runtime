# SPDX-License-Identifier: Apache-2.0
"""Check typing, instantiation and execution against a fresh WasmCert-Coq v1.0 build."""

import argparse
from pathlib import Path
import re
import subprocess
import tempfile

import context_cases
from wasmcert import REV, SHA256, function_examples, proof_table, signatures, single_function, source


def equations(path, first, last=None):
    """Read both sides of each AnTT equation, preserving its free variables."""
    _, text = path.read_text().split(first)
    _, text = text.split("\n", 1)
    if last:
        text, _ = text.split(last)
    rules = []
    for line in text.splitlines():
        if not line or line.startswith("--") or re.fullmatch(r"(abbrev|unfoldable) (pub )?\w+ : [^=]+", line):
            continue
        if not re.fullmatch(r"[a-zA-Z0-9_ (),=∷\[\]|&.?:↦%/ℕℤ×≡⊥⊤⊎→<+λ{};^*\-]+", line):
            raise ValueError(f"Unsupported equation in {path}: {line}")
        if line.startswith((" ", "}", "]")) and rules:
            rules[-1] += "\n" + line
        else:
            rules.append(line)
    return rules


def coq_term(term):
    """Translate the small fragment used by the shared equations."""
    # Indexed keeps the type-relevant fields of imports and declarations.
    # Its context fields are flattened, and the index reader is a parameter.
    for source, target in (
        ("m.name", "m.(provider_name)"), ("m.exports", "(provider_exports m)"),
        ("splice flat x.0 x.1", "splice flat (fst x) (snd x)"),
        ("value.0", "(fst value)"), ("value.1", "(snd value)"),
        ("Binary.read", "read"), ("R.literal", "literal"), ("g.0", "(fst (fst g))"),
        (" % ", " mod "), ("out.0", "fst out"), ("out.1", "snd out"),
        ("item.2", "(descriptor_of item)"),
        ("d.0", "(fst d)"), ("d.1", "(snd d)"),
        ("(conversion op).0", "fst (conversion op)"),
        ("(conversion op).1", "snd (conversion op)"),
        ("f.ctx.", "f.ctx_"), ("f.ret", "f.result"),
        ("tail.0", "fst tail"), ("tail.1", "snd tail"),
        ("drop 1 flags", "skipn 1 flags"), ("f.1.0", "(fst (snd f))"),
        ("segment B.vector", "segment CodeSection.vector"),
        ("Code.code", "CodeSection.code"), ("W.module_value", "module_value"),
        ("let b : Counts =", "let b : Counts :="),
        ("B.width", "width"), ("B.tags", "tags"), ("B.vector", "vector"),
        ("λ (max : Option ℕ).", "fun max : option nat =>"),
        ("let max : ℕ =", "let max : nat :="), ("x.2", "(descriptor_of x)"),
        ("I.equal", "equal"), ("W.parts", "Parts"),
        ("W.matches", "matches"), ("B.container", "container is_utf8"),
        ("B.type_section", "type_section"), ("Some (zero, rest)", "Some (O, rest)"),
        ("item.0", "(fst item)"), ("index.0", "(fst index)"), ("x.1", "(snd x)"),
        ("[ (index, value) ]", "((index, value) :: nil)"),
        ("[ local_read locals args (fst index) ]", "((local_read locals args (fst index)) :: nil)"),
        ("read_u32 bytes", "IndexDecoding.read bytes"),
        ("x.0", "(fst (fst x))"), ("[ x ]", "(x :: nil)"),
        ("[ counts.0, counts.1, counts.2, counts.3 ]",
         "(counts.0 :: counts.1 :: counts.2 :: counts.3 :: nil)"),
        ("R.index", "IndexDecoding.index"), ("V.exit_type", "exit_type"),
        ("B.read", "read"), ("get_elem?", "List.nth_error"),
        ("V.variable_effect", "variable_effect"), ("V.expand", "expand"),
        ("V.vars", "vars"), ("Decl.index", "index"),
        ("W.Global", "Global"), ("W.Func", "Func"),
        ("(memory env.memory", "(memory_step env.memory"),
    ):
        term = term.replace(source, target)

    # AnTT's four index spaces form a left-associated tuple in Coq.
    def count_field(match):
        name, index = match.groups()
        projections = ("fst (fst (fst {}))", "snd (fst (fst {}))", "snd (fst {})", "snd {}")
        return "(" + projections[int(index)].format(name) + ")"

    term = re.sub(r"\b(counts|a|b|c|part)\.([0-3])\b", count_field, term)
    term = re.sub(r"\b(env|f|s)\.(\w+)", r"\1.(\2)", term)
    if "module_value" in term:
        # Section parsers shadow these field names inside the assembly rule.
        term = re.sub(r"s\.\((exports|start|elements|code)\)", r"s.(ModuleFraming.\1)", term)
    if "record {" in term:
        term = term.replace("record {", "{|").replace("}", "|}").replace(" = ", " := ")
    term = re.sub(r"λ \(d : (W\.Definition|Declaration)\)\.", "fun d =>", term)
    term = term.replace("∷", "::").replace("[]", "nil")
    term = re.sub(r"\[ (t|\d+(?:, \d+)*) \]",
                  lambda m: "(" + m[1].replace(", ", " :: ") + " :: nil)", term)
    term = term.replace("Option (ℕ × Bool)", "option (nat * bool)")
    term = re.sub(r"let (\w+(?: : option \(nat \* bool\))?) =", r"let \1 :=", term)
    term = re.sub(r"\belim ", "match ", term)
    term = re.sub(r"\bend\b", "delimiter", term)
    return term.replace("[", "with").replace("↦", "=>").replace("]", "end")


def bridge_proof():
    # Match the entire left-hand side exactly once so missing, duplicated
    # or unrecognised cases fail before Coq checks the propositions.
    root = Path(__file__).resolve().parents[1]
    specs = root / "specs/Lib.antt"
    scoped = root / "proofs/ScopedTyping.antt"
    validation = root / "proofs/Validation.antt"
    declarations = root / "proofs/Declarations.antt"
    rules = equations(specs, "abbrev pub value_type :", "abbrev pub vector :")
    rules += result_type_equations()
    rules += equations(root / "proofs/FrameRules.antt", "Active = Option (Bool × List ℕ)")
    rules += equations(scoped, "abbrev fresh : Active", "abbrev Agrees :")
    definitions = equations(root / "specs/Operators.antt", "abbrev pub conversion :")
    definitions += equations(validation, "abbrev pub variable_effect :", "abbrev variable :")
    definitions += equations(declarations, "abbrev pub index :", "pub lookup :")
    definitions += equations(scoped, "abbrev pub project :", "selected :")
    definitions += equations(validation, "abbrev table :", "pub consistent :")
    definitions += equations(validation, "abbrev pub exit_type :", "pub exits :")
    definitions += equations(scoped, "abbrev jump :", "same_labels :")
    definitions += equations(scoped, "abbrev variable :", "variables :")
    definitions += equations(scoped, "abbrev call :", "calls :")
    # For pattern matching definitions the template supplies the Coq
    # constructor pattern and the AnTT equation supplies its entire body.
    clauses = equations(specs, "abbrev pub import_counts :", "abbrev Export :")
    clauses += equations(scoped, "abbrev leaf :", "leaf_correct :")
    clauses += equations(validation, "abbrev uniform :", "abbrev table :")
    clauses += equations(validation, "abbrev pub expand :", "pub repeated :")
    clauses += equations(validation, "abbrev pub vars :", "pub global :")
    clauses += equations(declarations, "abbrev function_types :", "abbrev pub index :")
    return fill("TypingBridge", rules, definitions, clauses)


def index_proof():
    proofs = Path(__file__).resolve().parents[1] / "proofs"
    binary = proofs / "Binary.antt"
    clauses = equations(binary, "abbrev terminal :", "abbrev pub field :")
    clauses += equations(binary, "abbrev pub width :", "pub sound :")
    clauses += equations(proofs / "Reduction.antt", "abbrev pub index :", "abbrev pub skip :")
    clauses += equations(proofs / "Reduction.antt", "abbrev pub signed_digits :", "abbrev pub literal :")
    definitions = equations(binary, "abbrev pub read :", "pub value :")
    return fill("IndexDecoding", [], definitions, clauses)


def function_bridge():
    scoped = Path(__file__).resolve().parents[1] / "proofs/ScopedTyping.antt"
    clauses = equations(scoped, "abbrev memory :", "access :")
    clauses += equations(scoped, "abbrev pub check :", "abbrev check_function :")
    definitions = equations(scoped, "abbrev check_function :", "abbrev Agrees :")
    return fill("FunctionBridge", [], definitions, clauses)


def stream_proof():
    proofs = Path(__file__).resolve().parents[1] / "proofs"
    ins = proofs / "Instructions.antt"
    clauses = equations(ins, "abbrev fields :", "abbrev table :")
    clauses += equations(proofs / "Binary.antt", "abbrev pub tags :", "pub types :")
    definitions = equations(ins, "abbrev table :", "pub targets :")
    definitions += equations(ins, "abbrev pub nest :", "abbrev pub parse :")
    clauses += equations(ins, "abbrev pub parse :", "pub nested :")
    clauses += equations(proofs / "FunctionTyping.antt", "abbrev pub emit :", "abbrev advance :")
    return fill("BodyStream", [], definitions, clauses)


def section_proof():
    proofs = Path(__file__).resolve().parents[1] / "proofs"
    ins = proofs / "Instructions.antt"
    definitions = equations(proofs / "Binary.antt", "abbrev pub vector :", "abbrev pub Raw :")
    definitions += equations(ins, "abbrev body :", "pub single :")
    clauses = equations(ins, "abbrev groups :", "pub locals :")
    clauses += equations(ins, "abbrev bodies :", "pub functions :")
    clauses += equations(ins, "abbrev pub code :", "pub exact :")
    return fill("CodeSection", [], definitions, clauses)


def function_sections():
    proofs = Path(__file__).resolve().parents[1] / "proofs"
    binary = proofs / "Binary.antt"
    decl = proofs / "Declarations.antt"
    clauses = equations(decl, "abbrev pub function :", "abbrev binary :")
    clauses += equations(binary, "abbrev signature :", "pub one :")
    clauses += equations(binary, "abbrev declarations :", "abbrev checked :")
    clauses += equations(binary, "abbrev pub type_section :", "pub typed :")
    clauses += equations(decl, "abbrev pub items :", "abbrev pub name :")
    return fill("FunctionSections", [], [], clauses)


def framing_proof():
    proofs = Path(__file__).resolve().parents[1] / "proofs"
    binary = proofs / "Binary.antt"
    definitions = equations(binary, "abbrev allowed :", "abbrev pub parse :")
    definitions += equations(binary, "abbrev collect :", "abbrev index :")
    definitions += equations(binary, "abbrev empty :", "pub header :")
    clauses = equations(proofs / "Imports.antt", "abbrev pub equal :", "pub equality :")
    clauses += equations(binary, "abbrev pub parse :", "abbrev collect :")
    clauses += equations(binary, "abbrev index :", "abbrev scan :")
    return fill("ModuleFraming", [], definitions, clauses)


def unicode_names():
    binary = Path(__file__).resolve().parents[1] / "proofs/Binary.antt"
    rules = equations(binary, "abbrev continuation :", "pub produced :")
    names = "; ".join(byte_list(name) for name, _ in context_cases.name_cases)
    valid = "; ".join("false" if status else "true" for _, status in context_cases.name_cases)
    return fill("UnicodeNames", [], [], rules) + f"""
Example shared_names :
  map (fun raw => utf8 (bytes raw)) [{names}] = [{valid}].
Proof. vm_compute. reflexivity. Qed.
"""


def context_proof():
    root = Path(__file__).resolve().parents[1]
    decl = root / "proofs/Declarations.antt"
    definitions = equations(decl, "abbrev pub name :", "pub text :")
    definitions += equations(decl, "abbrev pub external :", "abbrev pub function :")
    definitions += equations(decl, "abbrev pub definition :", "pub unique :")
    clauses = equations(decl, "abbrev bounds :", "pub allowed :")
    clauses += equations(decl, "abbrev resource :", "abbrev pub definition :")
    clauses += equations(root / "specs/Lib.antt", "abbrev pub matches :", "abbrev pub unique :")
    clauses += equations(root / "proofs/Sections.antt", "abbrev sources :", "pub tags :")
    return fill("ContextDecoding", [], definitions, clauses)


def module_context():
    sections = Path(__file__).resolve().parents[1] / "proofs/Sections.antt"
    definitions = equations(sections, "abbrev width :", "pub size :")
    definitions += equations(sections, "abbrev init :", "pub initialized :")
    definitions += equations(sections, "abbrev pub decode :", "pub decoded :")
    clauses = equations(sections, "abbrev constant :", "pub expression :")
    return fill("ModuleContext", [], definitions, clauses) + shared_contexts()


def module_validation():
    sections = Path(__file__).resolve().parents[1] / "proofs/Sections.antt"
    definitions = equations(sections, "abbrev count_at :", "pub fits :")
    definitions += equations(sections, "abbrev exported :", "pub export :")
    definitions += equations(sections, "abbrev exports :", "pub distinct :")
    definitions += equations(sections, "abbrev functions_in :", "pub functions_read :")
    clauses = equations(sections, "abbrev available :", "pub fresh :")
    clauses += equations(sections, "abbrev names :", "abbrev exports :")
    clauses += equations(sections, "abbrev start :", "pub startup :")
    clauses += equations(sections, "abbrev refs :", "pub indices :")
    clauses += equations(sections, "abbrev segment :", "abbrev read_segment :")
    clauses += equations(sections, "abbrev counts :", "pub imported :")
    clauses += equations(sections, "abbrev resource :", "abbrev assemble :")
    clauses += equations(sections, "Option (List Definition) → Option W.Module", "pub assembled :")
    definitions += equations(sections, "abbrev pub decode :", "pub decoded :")
    return fill("ModuleValidation", [], definitions, clauses) + shared_sections()


def library_names():
    binary = Path(__file__).resolve().parents[1] / "proofs/Binary.antt"
    rules = equations(binary, "abbrev trailing :", "text_agrees :")
    return fill("LibraryNames", [], [], rules)


def checked_module():
    root = Path(__file__).resolve().parents[1]
    specs = root / "specs/Lib.antt"
    rules = equations(specs, "abbrev present :", "abbrev pub checked_definition :")
    rules += equations(root / "proofs/ScopedTyping.antt", "abbrev pub accepts :", "pub agrees : (code")
    rules += equations(specs, "abbrev pub valid_bodies :", "abbrev pub exported :")
    clauses = []
    for rule in rules:
        lhs, rhs = rule.split(" =", 1)
        # A context takes the remaining fields of ScopedTyping's function
        # record. A decoded module is split into its two decoder records.
        for field, term in (
            ("let f : D.Function = record { ctx = ctx; params = ps; groups = groups; ret = W.result_type rs; }",
             "let f = ctx ps groups (TypingBridge.FrameRules.result_type rs)"),
            ("project f", "I.project f"), ("f.ret", "(I.result f)"),
            ("func.1", "(snd func)"), ("body.0", "(fst body)"), ("body.1", "(snd body)"),
            ("decode_module input", "ModuleValidation.decode LibraryNames.name_test input"),
            ("Some m ↦", "Some (m, extra) ↦"), ("(Some m) None", "(Some (m, extra)) None"),
            ("import_counts ", "I.import_counts "), ("m.imports", "(imported m)"),
            ("m.types", "(signatures m)"), ("m.functions", "(declarations m)"),
            ("m.globals", "(variables m)"), ("m.table", "(table m)"),
            ("m.memory", "(memory m)"), ("m.code", "(bodies m)"),
        ):
            rhs = rhs.replace(field, term)
        clauses.append(lhs + " =" + rhs)
    return fill("CheckedModule", [], [], clauses) + shared_functions()


def import_resolution():
    imports = Path(__file__).resolve().parents[1] / "proofs/Imports.antt"
    clauses = equations(imports, "abbrev find :", "abbrev pub module_id :")
    definitions = equations(imports, "abbrev pub module_id :", "abbrev pub field :")
    definitions += equations(imports, "abbrev pub address :", "pub redirected :")
    clauses += equations(imports, "abbrev pub field :", "pub numbered :")
    clauses += equations(imports, "abbrev fits :", "pub limits :")
    clauses += equations(imports, "abbrev kind :", "abbrev check :")
    clauses += equations(imports, "abbrev pub resolve :", "abbrev install :")
    init = imports.with_name("Initialization.antt")
    resources = equations(init, "abbrev globals :", "pub defined :")
    resources += equations(init, "abbrev table :", "abbrev image :")
    resources += equations(init, "List DataSegment → Option (Option MemoryRef × List LinearMemory)", "pub bytes :")
    for rule in resources:
        rule = rule.replace("let g : GlobalRef =", "let g =").replace("let cap : ℕ =", "let cap =")
        rule = rule.replace("mem.0", "(fst mem)").replace("[ g ]", "(g :: nil)")
        rule = rule.replace("[ after ]", "(after :: nil)")
        rule = re.sub(r"\bd\.([0-3])", r"part.\1", rule)
        clauses.append(rule)
    return fill("ImportResolution", [], definitions, clauses)


def segment_placement():
    proofs = Path(__file__).resolve().parents[1] / "proofs"
    memory = proofs / "CoreMemory.antt"
    clauses = equations(proofs / "Initialization.antt", "abbrev place :", "pub data_ranges :")
    clauses += equations(memory, "abbrev pub splice :", "pub replace_matches :")
    clauses += equations(memory, "abbrev pub initialize :", "pub commit_matches :")
    return fill("SegmentPlacement", [], [], clauses)


def read_equations():
    root = Path(__file__).resolve().parents[1]
    return equations(root / "specs/Linear.antt", "abbrev pub read_byte :", "abbrev pub pad :")


def load_equations():
    root = Path(__file__).resolve().parents[1]
    return equations(root / "specs/Linear.antt", "abbrev pub load_bytes :", "abbrev pub grow :")


def load_bytes():
    root = Path(__file__).resolve().parents[1]
    definitions = equations(root / "specs/Linear.antt", "abbrev pub address :", "abbrev pub read_byte :")
    load, = equations(root / "specs/Lib.antt", "abbrev memory_load :", "abbrev pub memory_access :")
    load = load.replace("m.0", "(count m)").replace("m.2", "(snd m)")
    load = load.replace("[ cond narrow (x % 2 ^ 32) x ]", "(cond narrow (x % 2 ^ 32) x :: nil)")
    return fill("LoadBytes", [], definitions, [*load_equations(), load])


def store_equations():
    root = Path(__file__).resolve().parents[1]
    memory = root / "specs/Linear.antt"
    return (equations(memory, "abbrev pub pad :", "abbrev pub load_bytes :") +
            equations(root / "specs/Lib.antt", "abbrev pub commit :", "abbrev pub store_bytes :"))


def store_views():
    root = Path(__file__).resolve().parents[1]
    lib = root / "specs/Lib.antt"
    init = root / "proofs/Initialization.antt"
    pad, put, *writes = store_equations()
    definitions = [*read_equations(), put]
    clauses = [pad] + [rule.replace("item.0", "(fst item)").replace("item.1", "(snd item)")
                       for rule in writes]
    segment, = equations(init, "abbrev segment :", "pub functions :")
    clauses.append(segment.replace("part.0", "(fst part)").replace(
        "part.1", "(snd part)").replace("I.address", "FunctionAddresses.address"))
    for rule in equations(lib, "abbrev pub table_lookup :", "abbrev pub indirect :"):
        rule = rule.replace("part.0", "(fst (fst part))").replace("part.1", "(snd (fst part))")
        clauses.append(re.sub(r"\bat\b", "pos", rule.replace("part.2", "(snd part)")))
    return fill("StoreViews", [], definitions, clauses)


def truncation():
    core = Path(__file__).resolve().parents[1] / "proofs/CoreFloat.antt"
    rules = equations(core, "abbrev checked :", "abbrev pub TruncOp :")
    return fill("Truncation", [], [], rules)


def truncation_bits():
    core = Path(__file__).resolve().parents[1] / "proofs/CoreFloat.antt"
    rules = equations(core, "abbrev pub select :", "abbrev pub code :")
    rules += equations(core, "abbrev pub source :", "pub trunc32 :")
    rules += equations(core, "abbrev trunc_fields :", "integer_fields :")
    return fill("TruncationBits", [], [], rules)


def write_equations():
    specs = Path(__file__).resolve().parents[1] / "specs/Lib.antt"
    return equations(specs, "abbrev pub write_byte :", "abbrev pub cycle :")


def cycle_equations():
    specs = Path(__file__).resolve().parents[1] / "specs/Lib.antt"
    return (equations(specs, "abbrev pub finish_values :", "abbrev pub call_enter :") +
            equations(specs, "abbrev pub resume :", "abbrev pub addresses :") +
            equations(specs, "abbrev pub cycle :", "abbrev pub execution :"))


def execution_equations():
    specs = Path(__file__).resolve().parents[1] / "specs/Lib.antt"
    return equations(specs, "abbrev pub execution :", "abbrev pub code_size :")


def runtime_cycle():
    root = Path(__file__).resolve().parents[1]
    rules = cycle_equations() + execution_equations()
    rules += equations(root / "proofs/Machine.antt", "abbrev pub project :", "pub pushed :")
    clauses = []
    for rule in rules:
        # Destructure the active frame and the last saved caller at their
        # binders. Coq nests the six fields in the opposite order to Lean.
        lhs, rhs = rule.split(" =", 1)
        rhs = rhs.replace("caller.4", "saved")
        for i, field in enumerate(("addr", "args", "ret", "control", "values", "locals")):
            rhs = re.sub(rf"\b(?:active|caller)\.{i}\b", field, rhs)
        for field in ("addr", "control"):
            rhs = rhs.replace(field + ".0", f"(fst {field})").replace(field + ".1", f"(snd {field})")
        rhs = rhs.replace("Some caller ↦", "Some (addr,args,ret,control,saved,locals) ↦")
        for source, target in (
            ("m.code", "(code m)"), ("body.1", "(snd body)"), ("machine.2", "(snd machine)"),
            (" : List ℕ =", " ="), (" : Control =", " ="), (" : Invocation =", " ="),
            ("[ byte ]", "(byte :: nil)"), ("take i callers", "firstn i callers"),
            ("Ok state ↦", "Ok (state, _) ↦"),
        ):
            rhs = rhs.replace(source, target)
        clauses.append(lhs + " =" + rhs)
    return fill("RuntimeCycle", [], [], clauses + entry_terms(run_equations()))


def instruction_equations():
    specs = Path(__file__).resolve().parents[1] / "specs/Lib.antt"
    return (equations(specs, "abbrev pub failed_step :", "abbrev pub skip_items :") +
            equations(specs, "abbrev pub call_enter :", "abbrev pub resume :") +
            equations(specs, "abbrev pub indirect :", "abbrev pub write_byte :"))


def runtime_float():
    specs = Path(__file__).resolve().parents[1] / "specs"
    rules = equations(specs / "Floating.antt", "abbrev round_op :")
    rules += equations(specs / "Conversions.antt", "abbrev narrow :")
    clauses = []
    for rule in rules:
        lhs, rhs = rule.split(" =", 1)
        for source, target in (
            ("(eq ", "(fp_eq "), ("(ne ", "(fp_ne "), ("(lt ", "(fp_lt "), ("(le ", "(fp_le "),
            ("(not ", "(negb "), ("(pos ", "(Z.of_nat "),
            ("toward_positive", "BinarySingleNaN.mode_UP"), ("toward_negative", "BinarySingleNaN.mode_DN"),
            ("toward_zero", "BinarySingleNaN.mode_ZR"), ("ties_even", "BinarySingleNaN.mode_NE"),
            ("(sqrt f ", "(square_root f "), ("(add f ", "(fp_add f "), ("(sub f ", "(fp_sub f "),
            ("(mul f ", "(fp_mul f "), ("(div f ", "(fp_div f "),
        ):
            rhs = rhs.replace(source, target)
        clauses.append(lhs + " =" + rhs)
    return fill("RuntimeFloat", [], [], clauses)


def runtime_operands():
    specs = Path(__file__).resolve().parents[1] / "specs/Lib.antt"
    rules = equations(specs, "abbrev pub fixed_bits :", "pub data Fault :")
    clauses = []
    for rule in rules:
        lhs, rhs = rule.split(" =", 1)
        for source, target in (
            ("[ cond (eqb top 0) next first ]", "(cond (eqb top 0) next first :: nil)"),
            ("[ value ]", "(value :: nil)"),
            ("[ numeric_constant op bytes ]", "(numeric_constant op bytes :: nil)"),
        ):
            rhs = rhs.replace(source, target)
        clauses.append(lhs + " =" + rhs)
    return fill("RuntimeOperands", [], [], clauses)


def runtime_memory():
    specs = Path(__file__).resolve().parents[1] / "specs"
    lib = specs / "Lib.antt"
    rules = equations(lib, "abbrev extend :", "abbrev pub Fits :")
    rules += equations(lib, "abbrev pub read_u32 :", "abbrev pub byte_vector :")
    rules += equations(lib, "abbrev pub memarg :", "abbrev pub branch_targets :")
    rules += equations(lib, "abbrev pub store_bytes :", "abbrev FrameState :")
    rules += equations(lib, "abbrev memory_store :", "abbrev memory_load :")
    rules += equations(lib, "abbrev pub memory_access :", "abbrev pub LocalState :")
    rules += equations(specs / "Linear.antt", "abbrev pub grow :")
    rules += equations(lib, "abbrev pub apply_memory :\n", "abbrev pub Entry :")
    clauses = []
    for rule in rules:
        lhs, rhs = rule.split(" =", 1)
        for source, target in (
            (" + by", " + delta"), ("leb by ", "leb delta "), (" - by", " - delta"),
            ("m.0", "(count m)"), ("m.1", "(maximum m)"), ("m.2", "(snd m)"),
            ("arg.1", "(snd (fst arg))"), ("step.0", "(fst (fst step))"),
            ("step.1", "(snd (fst step))"), ("step.2", "(snd step)"),
            ("[ (count m) ]", "((count m) :: nil)"), ("[ (snd (fst step)) ]", "((snd (fst step)) :: nil)"),
        ):
            rhs = rhs.replace(source, target)
        clauses.append(lhs + " =" + rhs)
    return fill("RuntimeMemory", [], [], clauses)


def runtime_control():
    lib = Path(__file__).resolve().parents[1] / "specs/Lib.antt"
    rules = equations(lib, "abbrev pub skip_items :", "abbrev pub Label :")
    rules += equations(lib, "abbrev pub transfer :", "abbrev pub tick_rule :")
    clauses = []
    for rule in rules:
        lhs, rhs = rule.split(" =", 1)
        for source, target in (
            ("let entry : Option ℕ =", "let entry ="), ("item.0", "(fst item)"),
            ("[ (entry, length values, carry) ]", "((entry, length values, carry) :: nil)"),
            ("drop start code", "skipn start code"),
            ("target_entry left rest", "target_entry remaining rest"),
        ):
            rhs = rhs.replace(source, target)
        clauses.append(lhs + " =" + rhs)
    return fill("RuntimeControl", [], [], clauses)


def tick_equations():
    specs = Path(__file__).resolve().parents[1] / "specs/Lib.antt"
    return (equations(specs, "abbrev pub tick_rule :\n", "unfoldable pub tick :")
            + equations(specs, "unfoldable pub tick :\n", "abbrev pub Invocation :"))


def runtime_instruction():
    specs = Path(__file__).resolve().parents[1] / "specs/Lib.antt"
    rules = equations(specs, "abbrev pub global_access :", "abbrev pub Activation :")
    rules += equations(specs, "abbrev pub advance :", "abbrev pub failed_step :")
    rules += tick_equations()
    clauses = []
    for rule in rules + instruction_equations():
        lhs, rhs = rule.split(" =", 1)
        # Destructure the three fields of the bottom-first activation.
        # apply_memory returns three fields, local/global access return two.
        for i, field in enumerate(("values", "store", "locals")):
            rhs = rhs.replace(f"frame.{i}", field)
        if lhs.startswith("advance "):
            rhs = rhs.replace("execute_step ", "RuntimeOperands.execute_step ")
            first, memory = rhs.split("apply_memory ")
            first = first.replace("pair.0", "(fst pair)").replace("pair.1", "(snd pair)")
            memory = memory.replace("pair.0", "(fst (fst pair))").replace("pair.1", "(snd (fst pair))")
            rhs = first + "RuntimeMemory.apply_memory " + memory.replace("pair.2", "(snd pair)")
            rhs = re.sub(r"\bpair\b", "updated", rhs)
        for i, field in enumerate(("addr", "args", "ret", "control", "values", "locals")):
            rhs = rhs.replace(f"active.{i}", field)
            rhs = rhs.replace(f"caller.{i}", "params0" if i == 1 else field)
        for source, target in (
            ("refs.globals", "(global_refs refs)"), ("refs.memory", "(memory refs)"),
            ("store.globals", "(globals store)"), ("store.pages_left", "(pages_left store)"),
            ("store.output", "(output store)"), ("store.memories", "(memories store)"),
            ("control code", "RuntimeControl.control code"),
            ("local_access ", "LocalValues.local_access "), ("item.1", "(snd item)"),
            ("addr.0", "(fst addr)"), ("index.1", "(snd index)"), ("m.funcs", "(funcs m)"),
            ("m.refs.table", "(table (refs m))"), ("tab.0", "(fst (fst tab))"),
            ("lookup m.types", "List.nth_error (types m)"), ("matches_function", "RuntimeImports.matches_function"),
            ("func_addr", "Requests.func_addr"), ("m.refs.functions", "(functions (refs m))"),
            ("store.entries", "(entries store)"), ("read_u32 (snd item)", "IndexDecoding.read (snd item)"),
            ("tick m.refs", "tick (refs m)"), ("state.0", "(fst (fst state))"),
            ("state.1", "(snd (fst state))"), ("state.2", "(snd state)"),
            (" : Invocation =", " ="), ("[ saved ]", "(saved :: nil)"),
            ("Failed ", "RuntimeCycle.Failed "), ("Next ", "RuntimeCycle.Next "),
        ):
            rhs = rhs.replace(source, target)
        clauses.append(lhs + " =" + rhs)
    return fill("RuntimeInstruction", [], [], clauses)


def host_execution():
    machine = Path(__file__).resolve().parents[1] / "proofs/Machine.antt"
    rules = equations(machine, "abbrev read :", "abbrev slot :")
    for rule in write_equations():
        rule = re.sub(r"\bstore\.(\w+)", r"store.(\1)", rule)
        rules.append(rule.replace("[ value ]", "(value :: nil)"))
    return fill("HostExecution", [], [], rules)


def initialization():
    init = Path(__file__).resolve().parents[1] / "proofs/Initialization.antt"
    rules = equations(init, "abbrev entries :", "pub table_ranges :")
    rules += equations(init, "abbrev pages :", "pub charged :")
    rules += equations(init, "abbrev image :", "abbrev memory :")
    rules += equations(init, "abbrev pub initialize :", "pub exact :")
    clauses = []
    for rule in rules:
        for field, term in (
            ("m.0", "(fst (fst m))"), ("m.1", "(snd (fst m))"), ("m.2", "(snd m)"),
            ("refs.table", "(table refs)"), ("refs.globals", "(global_refs refs)"),
            ("refs.functions", "(functions refs)"), ("refs.memory", "(memory refs)"),
            ("m.table", "(ModuleContext.table source)"), ("m.memory", "(ModuleContext.memory source)"),
            ("m.globals", "(ModuleContext.variables source)"), ("m.elements", "(ModuleValidation.elements extra)"),
            ("m.data_segments", "(ModuleValidation.data extra)"), ("s.globals", "(globals s)"),
            ("s.entries", "(HostExecution.entries s)"), ("bindings ", "bind "),
            ("elim (globals ", "elim (R.globals value "),
            ("elim (memory ", "elim (R.memory image set "), ("let tab = table ", "let tab = R.table "),
            ("(place refs ", "(place value refs "),
        ):
            rule = rule.replace(field, term)
        clauses.append(rule)
    return fill("Initialization", [], [], clauses)


def lookup_equations():
    specs = Path(__file__).resolve().parents[1] / "specs/Lib.antt"
    return equations(specs, "abbrev pub provider :", "abbrev pub matches_function :")


def request_id_equations():
    specs = Path(__file__).resolve().parents[1] / "specs/Lib.antt"
    return equations(specs, "abbrev pub request_id :", "pub data Response :")


def export_equations():
    specs = Path(__file__).resolve().parents[1] / "specs/Lib.antt"
    return equations(specs, "abbrev pub exported :", "abbrev pub accepts :")


def index_equations():
    specs = Path(__file__).resolve().parents[1] / "specs/Lib.antt"
    return equations(specs, "abbrev pub at_index :", "abbrev pub func_addr :")


def address_equations():
    specs = Path(__file__).resolve().parents[1] / "specs/Lib.antt"
    return (equations(specs, "abbrev pub func_addr :", "abbrev pub provider :") +
            equations(specs, "abbrev pub read_global :", "abbrev pub const_value :"))


def batch_equations():
    specs = Path(__file__).resolve().parents[1] / "specs/Lib.antt"
    return equations(specs, "List ℕ → Requests → Result Report Fault", "-- Element and data writes")


def requests():
    rules = export_equations() + address_equations() + lookup_equations() + request_id_equations() + batch_equations()
    clauses = []
    for rule in rules:
        # Project RefValue to its current bytes. The two Result types have
        # distinct constructors in Coq. Preserve the inner invocation result.
        lhs, rhs = rule.split(" =", 1)
        if lhs.startswith("exported "):
            rhs = rhs.replace("item.0", "(fst (fst item))").replace("item.1", "(snd (fst item))")
            rhs = rhs.replace("item.2", "(snd item)")
        for field, term in (
            ("text_eq", "ModuleFraming.equal"), ("m.name", "(MeteredCalls.name m)"),
            ("name.now", "name"), ("m.exports", "(exports m)"),
            ("item.0.now", "(fst (fst item))"), ("item.1", "(snd (fst item))"),
            ("item.2", "(snd item)"), ("m.refs.functions", "(functions (refs m))"),
            ("m.refs.globals", "(global_refs (refs m))"), ("store.globals", "(globals store)"),
            ("store.output", "(output store)"), ("store.pages_left", "(pages_left store)"),
            ("budget.1", "(snd budget)"), ("let response : Response =", "let response ="),
            ("let (outcome, left) =", "let '(outcome, remaining) :="),
            ("next left pages", "next remaining pages"), ("Err Unsupported", "Failure Unsupported"),
            ("Err fault", "Failure fault"), ("Ok (response,", "Success (response,"),
        ):
            rhs = rhs.replace(field, term)
        clauses.append(lhs + " =" + rhs)
    return fill("Requests", [], [], clauses)


def runtime_imports():
    specs = Path(__file__).resolve().parents[1] / "specs/Lib.antt"
    rules = equations(specs, "abbrev pub matches_function :", "abbrev pub resolve_imports :")
    rules += equations(specs, "Bindings → List Import → Option Bindings", "abbrev pub read_global :")
    clauses = []
    for rule in rules:
        lhs, rhs = rule.split(" =", 1)
        for field, term in (
            ("list_eq eqb", "ModuleFraming.equal"), ("lookup types", "List.nth_error types"),
            ("addr.0", "(fst addr)"), ("addr.1", "(snd addr)"), ("m.funcs", "(funcs m)"),
            ("f.1.1", "(snd (snd f))"), ("sig.0", "(fst sig)"), ("sig.1", "(snd sig)"),
            ("item.0", "(fst (fst item))"), ("item.1", "(snd (fst item))"),
            ("item.2", "(snd item)"), ("m.exports", "(exports m)"),
            ("tab.1", "(snd (fst tab))"), ("tab.2", "(snd tab)"),
            ("mem.0", "(fst mem)"), ("mem.1", "(snd mem)"), ("actual.0", "(fst (fst actual))"),
            ("g.1", "(snd (fst g))"), ("g.2", "(snd g)"),
            ("[ addr ]", "(addr :: nil)"), ("[ g ]", "(g :: nil)"), ("bindings ", "bind "),
        ):
            rhs = rhs.replace(field, term)
        for field in ("functions", "globals", "table", "memory"):
            project = "global_refs" if field == "globals" else field
            rhs = rhs.replace("m.refs." + field, f"({project} (MeteredCalls.refs m))")
            rhs = rhs.replace("refs." + field, f"({project} refs)")
        clauses.append(lhs + " =" + rhs)
    return fill("RuntimeImports", [], [], clauses)


def linked_startup():
    specs = Path(__file__).resolve().parents[1] / "specs/Lib.antt"
    rule, = equations(specs, "abbrev pub instantiate :", "pub data Provider :")
    lhs, rhs = rule.split(" =", 1)
    # Input is the checked module split into the decoder's two records.
    # Initialization.exact and charged supply the allocation and reserve
    # equations. Only the outer Result uses Loaded and Failed.
    for field, term in (
        ("let failure : Result World Fault =", "let failure ="),
        ("let expect_trap : Bool =", "let expect_trap ="),
        ("(checked_module input)", "input"), ("Some m ↦", "Some (source, extra) ↦"),
        ("allocate id imports store m.table m.memory m.globals m.elements m.data_segments",
         "Initialization.initialize id imports store source extra"),
        ("reserve m.memory", "Initialization.budget (ModuleContext.memory source)"),
        ("store.pages_left", "(pages_left store)"), ("store.memories", "(memories store)"),
        ("m.types", "(ModuleContext.signatures source)"), ("m.imports", "(ModuleContext.linked source)"),
        ("m.functions", "(ModuleContext.declarations source)"), ("m.code", "(ModuleContext.bodies source)"),
        ("m.exports", "(ModuleValidation.labels extra)"), ("m.start", "(ModuleValidation.startup extra)"),
        ("resolve_imports ", "RuntimeImports.resolve_imports "), ("bindings ", "bind "),
        ("refs.functions", "(functions refs)"), ("func_addr ", "Requests.func_addr "),
        ("[ linked ", "(linked "), (" refs ]", " refs :: nil)"),
        ("let (outcome, left) =", "let '(outcome, remaining) :="), (", left)", ", remaining)"),
        ("Ok (instances,", "Loaded (instances,"), ("Ok (next,", "Loaded (next,"),
    ):
        rhs = rhs.replace(field, term)
    rhs = re.sub(r"allocated\.(\w+)", r"(HostExecution.\1 allocated)", rhs)
    rhs = re.sub(r"\bErr (?!\()", "Failed ", rhs)
    clauses = [lhs + " =" + rhs]
    # The world is a left-associated triple. As in Requests, RefValue
    # projects to the bytes supplied by the caller.
    rules = equations(specs, "abbrev pub input_instance :", "abbrev pub Providers :")
    rules += provider_equations()
    for rule in rules:
        lhs, rhs = rule.split(" =", 1)
        for field, term in (
            ("let sig : List ℕ × List ℕ =", "let sig ="),
            ("let exports : List Export =", "let exports ="),
            ("let loaded : Result World Fault =", "let loaded ="),
            ("[ (slot, 127, false) ]", "((slot, 127, false) :: nil)"),
            ("[ sig ]", "(sig :: nil)"), ("[ (0, sig) ]", "((0, sig) :: nil)"),
            ("[ length bytes ]", "(length bytes :: nil)"), ("[ m ]", "(m :: nil)"),
            ("bindings ", "bind "), ("item.0.now", "(fst item)"), ("item.1", "(snd item)"),
            ("provider world.0", "Requests.provider instances"), ("world.0", "instances"),
            ("world", "(instances, store, budget)"), ("Ok ", "Loaded "), ("Err ", "Failed "),
            ("instantiate (instances, store, budget)", "instantiate instances store budget"),
        ):
            rhs = rhs.replace(field, term)
        rhs = re.sub(r"store\.(\w+)", r"(HostExecution.\1 store)", rhs)
        rhs = re.sub(r"\[ (\(\[ .*?\], \d, \d\)(?:, \(\[ .*?\], \d, \d\))?) \]",
                     lambda m: "(" + m[1].replace("), (", ") :: (") + " :: nil)", rhs)
        clauses.append(lhs + " =" + rhs)
    return fill("LinkedStartup", [], [], clauses)


def provider_equations():
    specs = Path(__file__).resolve().parents[1] / "specs/Lib.antt"
    return equations(specs, "abbrev pub load_providers :", "abbrev pub Octets :")


def invoke_equations():
    specs = Path(__file__).resolve().parents[1] / "specs/Lib.antt"
    return equations(specs, "abbrev pub invoke :")


def linked_requests():
    rule, = invoke_equations()
    lhs, rhs = rule.split(" =", 1)
    for field, term in (
        ("load_providers ([], empty_store pages, (budget, 0))", "load_providers ([], Initialization.empty pages, (budget, 0))"),
        ("Ok world", "S.Loaded (all,s,remaining)"), ("world.0", "all"),
        ("instantiate world", "instantiate all s remaining"), ("Ok (instances,", "S.Loaded (instances,"),
        ("Err fault ↦ Err fault", "S.Failed fault ↦ Q.Failure fault"),
        ("Success ↦", "Instantiation.Success ↦"),
    ):
        rhs = rhs.replace(field, term)
    return fill("LinkedRequests", [], [], [lhs + " =" + rhs])


def store_effects():
    proofs = Path(__file__).resolve().parents[1] / "proofs"
    memory = proofs / "ArrayMemory.antt"
    evaluation = proofs / "Evaluation.antt"
    rules = equations(proofs / "Reduction.antt", "abbrev pub skip :", "abbrev pub signed_digits :")
    rules += equations(proofs / "MemoryEffects.antt", "abbrev pub update :", "pub replaced :")
    rules += equations(proofs / "Globals.antt", "abbrev pub with_values :", "unfoldable pub Access :")
    rules += equations(evaluation, "abbrev top :", "abbrev selected :")
    rules += equations(evaluation, "abbrev pub global_step :", "abbrev returned :")
    rules += equations(memory, "abbrev slice :", "pub length_slice :")
    rules += equations(memory, "abbrev replace :", "pub stored :")
    rules += equations(proofs / "Machine.antt", "abbrev final_store :", "abbrev pub Derives :")
    clauses = []
    for rule in rules:
        for field, term in (
            ("(get_or refs.globals (index bytes) (0, 0, false)).0",
             "(fst (fst (get_or refs (IndexDecoding.index bytes) (0, 0, false))))"),
            ("store.globals", "(globals store)"), ("store.entries", "(entries store)"),
            ("store.output", "(output store)"), ("G.with_values", "with_values"),
            ("M.update", "update"), ("B.width", "MemoryLoads.width"),
            ("B.word", "MemoryLoads.word"), ("B.extend", "MemoryLoads.extend"),
            ("B.result_bits", "MemoryLoads.result_bits"), ("B.signed_load", "MemoryLoads.signed_load"),
            ("m.0", "(fst (fst m))"), ("m.1", "(snd (fst m))"), ("m.2", "(snd m)"),
            ("t.0", "(fst t)"), ("let slot : ℕ =", "let slot ="),
            ("let next : LinearMemory =", "let next ="), ("index (skip", "IndexDecoding.index (skip"),
        ):
            rule = rule.replace(field, term)
        clauses.append(rule)
    return fill("StoreEffects", [], [], clauses)


def control_targets():
    path = Path(__file__).resolve().parents[1] / "proofs/Continuations.antt"
    rules = equations(path, "abbrev distance :", "pub offsets :")
    clauses = []
    for rule in rules:
        for field, term in (
            ("index bs", "IndexDecoding.index bs"), ("R.skip", "StoreEffects.skip"),
            ("target.0", "(fst (fst target))"), ("target.1", "(snd (fst target))"),
            ("target.2", "(snd target)"), ("let resume : ℕ =", "let resume ="),
            ("let label : Label =", "let label ="), ("drop ", "skipn "),
        ):
            rule = rule.replace(field, term)
        clauses.append(rule)
    return fill("ControlTargets", [], [], clauses)


def frame_steps():
    proofs = Path(__file__).resolve().parents[1] / "proofs"
    reduction = proofs / "Reduction.antt"
    evaluation = proofs / "Evaluation.antt"
    rules = equations(reduction, "abbrev pub binary :", "abbrev truth :")
    rules += equations(reduction, "abbrev pub put :", "unfoldable pub reduce :")
    rules += equations(reduction, "unfoldable pub reduce :", "-- The following bridge")
    rules += equations(evaluation, "abbrev pub start :", "abbrev transfer :")
    rules += equations(evaluation, "abbrev access :", "abbrev top :")
    clauses = [rule.replace("R.reduce", "reduce").replace("index bytes", "IndexDecoding.index bytes")
               for rule in rules]
    return fill("FrameSteps", [], [], clauses)


def prepared_equations():
    specs = Path(__file__).resolve().parents[1] / "specs/Lib.antt"
    return equations(specs, "abbrev pub Octets :", "abbrev pub command :")


def command_proof():
    clauses = []
    for rule in prepared_equations():
        lhs, rhs = rule.split(" =", 1)
        # Provider pairs and left-associated request triples use different projections.
        rhs = rhs.replace("Supplied item.1", "Supplied (snd item)")
        rhs = rhs.replace("Arguments item.1", "Arguments (snd (fst item))")
        rhs = rhs.replace("λ item.", "fun item =>").replace("(i : ℕ) →", "forall i,")
        rhs = rhs.replace("Unit {0}", "True").replace("⊤", "True").replace(" × ", " /\\ ")
        clauses.append(lhs + " =" + rhs)
    return fill("Command", [], [], clauses + command_equations())


def command_equations():
    specs = Path(__file__).resolve().parents[1] / "specs/Lib.antt"
    return equations(specs, "abbrev pub command :", "abbrev pub invoke :")


def constant_equations():
    integer = Path(__file__).resolve().parents[1] / "specs/Integer.antt"
    return equations(integer, "abbrev pub constant_bits :", "abbrev pub compare :")


def integer_equations():
    """The implementation equations checked in both Lean and Coq."""
    root = Path(__file__).resolve().parents[1]
    integer = root / "specs/Integer.antt"
    return equations(integer, "abbrev pub compare :")


def integer_bridge():
    return fill("IntegerBridge", [], [], constant_equations() + integer_equations())


def numeric_steps():
    proofs = Path(__file__).resolve().parents[1] / "proofs"
    integer = proofs / "CoreInteger.antt"
    rules = equations(integer, "abbrev quotient :", "pub negative_bits :")
    rules += equations(integer, "abbrev pub calculate :", "pub unsigned_bound :")
    rules += equations(integer, "abbrev trailing :", "pub trailing_bound :")
    rules += equations(integer, "abbrev pub count :", "pub places_bound :")
    rules += equations(integer, "abbrev pub relation :", "pub compare_value :")
    rules += equations(integer, "abbrev pub by_width :", "abbrev pub type_code :")
    floating = proofs / "CoreFloat.antt"
    rules += equations(floating, "abbrev pub relation :", "pub comparison :")
    rules += equations(floating, "abbrev pub whole :", "pub round_zero :")
    rules += equations(floating, "abbrev extreme :", "pub signed_zeros :")
    rules += equations(floating, "abbrev pub converted :", "pub demotion :")
    rules += equations(proofs / "Reduction.antt", "abbrev truth :", "abbrev pub index :")
    clauses = []
    for rule in rules:
        for field, term in (
            ("I.by_width", "by_width"), ("I.count", "count_int"),
            ("eqb_ℤ", "Z.eqb"), ("(pos ", "(Z.of_nat "),
            ("signed n x /ℤ signed n y", "Z.quot (signed n x) (signed n y)"),
            ("signed n x %ℤ signed n y", "Z.rem (signed n x) (signed n y)"),
            ("bit_and ", "bitwise Z.land "), ("bit_or ", "bitwise Z.lor "),
            ("bit_xor ", "bitwise Z.lxor "),
            ("ltb_ℤ", "Z.ltb"), ("leb_ℤ", "Z.leb"),
            ("I.relation", "compare_int"), ("I.calculate", "calculate_int"),
            ("(eq ", "(fp_eq "), ("|| eq ", "|| fp_eq "), ("(lt ", "(fp_lt "), ("(not ", "(negb "),
            ("canonical_nan", "(positive_nan (typeof a))"),
            ("toward_positive", "BinarySingleNaN.mode_UP"), ("toward_negative", "BinarySingleNaN.mode_DN"),
            ("toward_zero", "BinarySingleNaN.mode_ZR"), ("ties_even", "BinarySingleNaN.mode_NE"),
            ("(sqrt f ", "(square_root f "), ("(add f ", "(fp_add f "), ("(sub f ", "(fp_sub f "),
            ("(mul f ", "(fp_mul f "), ("(div f ", "(fp_div f "),
            ("F.select", "TruncationBits.select"), ("F.source", "TruncationBits.source"),
            ("F.target", "Truncation.target"), ("F.integer", "truncate_bits"),
            ("F.whole", "whole"), ("F.converted", "convert_float"),
            ("F.relation", "compare_float"), ("F.calculate", "calculate_float"),
        ):
            rule = rule.replace(field, term)
        clauses.append(rule)
    return fill("NumericSteps", [], [], clauses)


def trace_equations():
    machine = Path(__file__).resolve().parents[1] / "proofs/Machine.antt"
    rules = equations(machine, "abbrev pub Derives :", "pub unique :")
    rules += equations(machine, "abbrev pub Prefix :", "trace_step :")
    return rules


def machine_trace():
    # A dependent pair with a list or store witness becomes an existential.
    clauses = []
    for rule in trace_equations():
        rule = rule.replace("out.0", "(fst out)").replace("out.1", "(snd out)")
        rule = rule.replace("(states : List Store) ×", "exists states : list store,")
        rule = rule.replace("(stop : Store) ×", "exists stop : store,")
        rule = rule.replace(" ≡ ", " = ").replace(" × ", " /\\ ").replace(" ⊎", " \\/")
        clauses.append(rule.replace("⊥", "False"))
    return fill("MachineTrace", [], [], clauses)


def metered_calls():
    proofs = Path(__file__).resolve().parents[1] / "proofs"
    machine = proofs / "Machine.antt"
    rules = equations(machine, "abbrev pub start :", "abbrev read :")
    rules += equations(proofs / "Imports.antt", "abbrev pub signature :", "pub accepts :")
    rules += equations(proofs / "Structured.antt", "abbrev pub structure :", "abbrev pub allowed :")
    rules += equations(proofs / "Globals.antt", "abbrev pub global :", "abbrev pub value :")
    rules += equations(proofs / "MemoryEffects.antt", "abbrev pub memory_op :", "abbrev pub writes :")
    rules += equations(machine, "abbrev slot :", "abbrev final_store :")
    # AnTT indexes each tuple from the left. Coq nests pairs on the left.
    clauses = []
    for rule in rules:
        rule = rule.replace("Some f.1", "Some (snd f)")
        for field, term in (
            ("f.0.0", "(fst (address f))"), ("f.0.1", "(snd (address f))"),
            ("f.3.0", "(pc f)"), ("f.3.1", "(labels f)"), ("f.3.2", "(operands f)"),
            ("f.0", "(address f)"), ("f.1", "(arguments f)"), ("f.2", "(returns f)"),
            ("f.3", "(snd (fst f))"), ("f.4", "(locals f)"), ("E.start", "FrameSteps.start"),
            ("pos.0", "(fst (fst pos))"), ("pos.1", "(snd (fst pos))"), ("pos.2", "(snd pos)"),
            ("part.0", "(fst (fst part))"), ("part.1", "(snd (fst part))"), ("part.2", "(snd part)"),
            ("m.refs.table", "(table (refs m))"), ("m.refs.functions", "(functions (refs m))"),
            ("m.refs", "(refs m)"), ("tab.0", "(fst (fst tab))"), ("m.types", "(types m)"),
            ("I.matches", "matches"), ("I.address", "F.address"), ("K.advance", "ControlTargets.advance"),
            ("G.global", "global"), ("M.memory_op", "memory_op"),
            ("E.global_step", "global_step"), ("A.reduce", "access"), ("E.move", "NumericSteps.step"),
            ("refs.memory", "(memory refs)"), ("pair.1", "(snd pair)"), ("pair.0", "(fst pair)"),
            ("S.structure", "structure"), ("let next : Frame =", "let next ="),
            ("actual.0", "(fst actual)"), ("actual.1", "(snd actual)"),
            ("sig.0", "(fst sig)"), ("sig.1", "(snd sig)"),
            ("addr.0", "(fst addr)"), ("addr.1", "(snd addr)"), ("body.1", "(snd body)"),
            ("m.funcs", "(funcs m)"), ("m.code", "(code m)"),
        ):
            rule = rule.replace(field, term)
        clauses.append(rule)
    return fill("MeteredCalls", [], [], clauses)


def argument_equations():
    specs = Path(__file__).resolve().parents[1] / "specs/Lib.antt"
    return equations(specs, "abbrev pub accepts :", "abbrev pub fixed_bits :")


def result_type_equations():
    specs = Path(__file__).resolve().parents[1] / "specs/Lib.antt"
    return equations(specs, "abbrev pub result_type :", "abbrev pub arguments :")


def size_equations():
    specs = Path(__file__).resolve().parents[1] / "specs/Lib.antt"
    return equations(specs, "abbrev pub code_size :", "-- Shared limit")


def run_equations():
    specs = Path(__file__).resolve().parents[1] / "specs/Lib.antt"
    return equations(specs, "abbrev pub run :", "abbrev pub Request :")


def entry_execution():
    root = Path(__file__).resolve().parents[1]
    machine = root / "proofs/Machine.antt"
    rules = argument_equations()
    rules += index_equations()
    rules += size_equations()
    rules += run_equations()
    rules += equations(machine, "abbrev pub size_of :", "pub linked :")
    rules += equations(machine, "abbrev pub frame :", "abbrev pub project :")
    rules += equations(root / "proofs/Continuations.antt", "abbrev pub view :", "-- Distance to")
    return fill("EntryExecution", [], [], entry_terms(rules))


def entry_terms(rules):
    clauses = []
    for rule in rules:
        for field, term in (
            # Keep the shared bound symbolic during kernel conversion.
            ("1500001", "(S 1500000)"),
            ("let invalid : Outcome × Fuel =", "let invalid ="),
            ("let entry : Invocation =", "let entry ="), ("let initial : Machine =", "let initial ="),
            ("let limit : ℕ =", "let limit ="), ("m.code", "(code m)"), ("m.funcs", "(funcs m)"),
            ("body.1", "(snd body)"), ("index.1", "(snd index)"), ("addr.1", "(snd addr)"),
            ("(get_or bodies (snd addr) ([], [])).1", "(snd (get_or bodies (snd addr) ([], [])))"),
            ("budget.0", "(fst budget)"), ("budget.1", "(snd budget)"),
            ("step.0", "(fst step)"), ("step.1", "(snd step)"),
            ("K.view", "view"), ("c.0", "(fst c)"), ("c.1", "(snd c)"),
        ):
            rule = rule.replace(field, term)
        if rule.startswith("frame "):
            for i, field in enumerate(("addr", "args", "ret", "control", "values", "locals")):
                rule = rule.replace(f"a.{i}", field)
        clauses.append(rule)
    return clauses


def local_values():
    specs = Path(__file__).resolve().parents[1] / "specs/Lib.antt"
    rules = equations(specs, "abbrev pub local_position :", "abbrev pub local_access :")
    rules += equations(specs, "List ℕ → LocalState → List ℕ → ℕ → List ℕ → Option (List ℕ × LocalState)",
                       "abbrev pub apply_memory :")
    return fill("LocalValues", [], [], rules)


def memory_loads():
    core = Path(__file__).resolve().parents[1] / "proofs/CoreMemory.antt"
    rules = equations(core, "abbrev pub word :", "pub memory_size :")
    definitions = equations(core, "abbrev pub width :", "pub widths :")
    definitions += equations(core, "abbrev pub result_bits :", "pub load_value :")
    return fill("MemoryLoads", [], definitions, rules)


def offset_evaluation():
    proofs = Path(__file__).resolve().parents[1] / "proofs"
    definitions = equations(proofs / "Reduction.antt", "abbrev pub literal :", "abbrev pub put :")
    clauses = equations(proofs / "Initialization.antt", "abbrev value :", "pub constant :")
    return fill("OffsetEvaluation", [], definitions, clauses)


def instantiation():
    linked = Path(__file__).resolve().parents[1] / "proofs/Linked.antt"
    clauses = equations(linked, "abbrev pub startup :", "pub completed :")
    clauses += equations(linked, "abbrev pub failed :", "abbrev pub loading :")
    return fill("Instantiation", [], [], clauses) + f"""
Example shared_trapping_start :
  let input := {byte_list(context_cases.trapping_start)} in
  match decode UnicodeNames.utf8 (bytes input) with
  | Some (m,x) =>
    let ts := [Tf nil nil] in
    let body := Function 0 nil (Plain (0,nil) Done) in
    let f0 := Build_module_func (Mk_typeidx 0) nil [BI_unreachable] in
    let wasm := build m ts [f0] nil nil nil x in
    let valid := validate ts [f0] nil nil nil nil ts body in
    bodies m = [flatten body] /\\ same_function body f0 /\\
    binary_format_parser.run_parse_module input = Some wasm /\\
    match link nil empty_store_record m wasm valid with
    | Some (s,inst,_,Some a) =>
      let f := Build_frame nil inst in
      reduce_trans (host_instance:=host_instance) (tt,s,f,[AI_invoke a]) (tt,s,f,[AI_trap])
    | _ => False
    end
  | None => False
  end.
Proof.
  split; [reflexivity|]. split; [repeat constructor|]. split; [reflexivity|].
  apply (simple_invocation _ _ Trapped). reflexivity.
Qed.
"""


def fill(name, rules, definitions, clauses):
    proof = Path(__file__).with_name(f"{name}.v.in").read_text()
    for rule in rules + definitions + clauses:
        lhs, rhs = rule.split(" =", 1)
        marker = f"@{lhs}@"
        if proof.count(marker) != 1:
            raise ValueError(f"Unexpected or duplicate AnTT equation for {lhs}")
        if rule in definitions:
            rule = rule.replace(" =", " :=", 1)
        elif rule in clauses:
            rule = rhs.strip()
        proof = proof.replace(marker, coq_term(rule))
    if "@" in proof:
        raise ValueError(f"Missing AnTT equation for {name}")
    return proof


def core_constructor(name, rule):
    """Translate a Core index mnemonic to its WasmCert constructor, independently of its opcode."""
    name = name.replace(r"\K{", "").replace("}", "").replace("\\", "").lower()
    tag, op = name.split(".")
    if rule in ("load", "loadn", "store", "storen"):
        kind, width, sign = re.fullmatch(r"(load|store)(8|16|32)?(?:_([su]))?", op).groups()
        packed = "None"
        if width:
            t = f"Tp_i{width}"
            packed = f"(Some ({t}, SX_{sign.upper()}))" if sign else f"(Some {t})"
        return f"BI_{kind} T_{tag} {packed}"
    stem, _, suffix = op.partition("_")
    if rule == "cvtop":
        source, _, sign = suffix.partition("_")
        if stem == "wrap":
            sign = "u"  # WasmCert represents i32.wrap_i64 as unsigned conversion.
        kind = "reinterpret" if stem == "reinterpret" else "convert"
        signed = f"(Some SX_{sign.upper()})" if sign else "None"
        return f"BI_cvtop T_{tag} CVO_{kind} T_{source} {signed}"
    if rule == "testop":
        return f"BI_testop T_{tag} TO_{op}"
    family = {"unop": "UO", "binop": "BO", "relop": "RO"}[rule]
    if stem in ("fmin", "fmax"):
        stem = stem[1:]
    operator = f"{family}{tag[0].upper()}_{stem}"
    if suffix:
        operator = f"({operator} SX_{suffix.upper()})"
    return f"BI_{rule} T_{tag} ({rule.capitalize()}_{tag[0]} {operator})"


def core_signature(effect):
    tags = {r"\I32": 127, r"\I64": 126, r"\F32": 125, r"\F64": 124}
    src, dest = re.fullmatch(r"\[(.*)\] \\to \[(.*)\]", effect).groups()
    inputs = [tags[t] for t in src.split("~")] if src else []
    # The index lists operands bottom first. AnTT pops the top first.
    top, second = reversed([64] * (2 - len(inputs)) + inputs)
    return top, second, tags[dest] if dest else 64


def instruction_index(grammar, index):
    # Core §5.4 gives two productions for if. Else and end delimit
    # instruction sequences and have their own rows in the index.
    productions = re.findall(r"^     \\hex\{([0-9A-F]{2})\}([^&]+)&\\Rightarrow& ([^~\s]+)", grammar, re.M)
    operands = {
        "": "Empty",
        r"~~\X{rt}{:}\Bblocktype~~(\X{in}{:}\Binstr)^\ast~~\hex{0B}": "BlockType",
        (r"~~\X{rt}{:}\Bblocktype~~(\X{in}_1{:}\Binstr)^\ast~~"
         r"\hex{05}~~(\X{in}_2{:}\Binstr)^\ast~~\hex{0B}"): "BlockType",
        r"~~l{:}\Blabelidx": "Index",
        r"~~l^\ast{:}\Bvec(\Blabelidx)~~l_N{:}\Blabelidx": "LabelVector",
        r"~~x{:}\Bfuncidx": "Index",
        r"~~x{:}\Btypeidx~~\hex{00}": "IndirectCall",
        r"~~x{:}\Blocalidx": "LocalIndex",
        r"~~x{:}\Bglobalidx": "Index",
        r"~~m{:}\Bmemarg": "MemArg",
        r"~~\hex{00}": "ZeroByte",
        r"~~n{:}\Bi32": "Signed32",
        r"~~n{:}\Bi64": "Signed64",
        r"~~z{:}\Bf32": "Float32Bits",
        r"~~z{:}\Bf64": "Float64Bits",
    }
    names = {}
    forms = ["Reserved"] * 256
    for code, body, name in productions:
        op = int(code, 16)
        body = "".join(body.split())
        if body not in operands:
            raise ValueError(f"Unknown Core immediate at {op:#x}: {body}")
        if op in names:
            if (name != names[op] or name != r"\IF" or forms[op] != "BlockType"
                    or r"\hex{05}" not in body):
                raise ValueError(f"Unexpected duplicate production for {op:#x}")
        elif r"\hex{05}" in body:
            raise ValueError("Missing if production without else")
        names[op] = name
        forms[op] = operands[body]
    if len(productions) != 171 or len(names) != 170 or 5 in names or 11 in names:
        raise ValueError("Unexpected Core 1.0 instruction grammar")
    names.update({5: r"\ELSE", 11: r"\END"})
    forms[5] = forms[11] = "Empty"
    memory, numeric, effects = [], [], []
    rows = [line for line in index.splitlines() if r"\hex{" in line]
    if len(rows) != 192:
        raise ValueError("Expected index rows for bytes 00 through BF")
    for op, row in enumerate(rows):
        fields = re.findall(r":math:`([^`]+)`", row)
        code = rf"\hex{{{op:02X}}}"
        if row.startswith("(reserved)") and fields == [code] and op not in names:
            continue
        if len(fields) < 2 or fields[1] != code or fields[0].split("~")[0] != names.get(op):
            raise ValueError(f"Core index disagrees with binary grammar at {op:#x}")
        if op < 0x28:
            continue
        effects.append(core_signature(fields[2]))
        if op <= 0x3E or op >= 0x45:
            rule, = re.findall(r"<valid-([^>]+)>", row)
            ctor = core_constructor(names[op], rule)
            (memory if op <= 0x3E else numeric).append(ctor)
    expected = [effect for _, effect in proof_table("memory_rows")]
    expected += [(64, 64, 127), (127, 64, 127)] + signatures()
    for op, (effect, row) in enumerate(zip(effects, expected, strict=True), 0x28):
        if effect != row:
            raise ValueError(f"Stack effect for {op:#x} differs from Core: {row} vs {effect}")
    return sorted(names), forms, memory, numeric


def archive_file(directory, repo, rev):
    return directory / f"{repo.split('/')[-1]}-{rev}.tar.gz" if directory is not None else None


def core_instructions(archives=None):
    rev, digest = Path(__file__).with_name("core-version").read_text().split()
    with source("WebAssembly/spec", rev, digest, archive_file(archives, "WebAssembly/spec", rev)) as archive:
        root = f"spec-{rev}/document/core"
        grammar = archive.extractfile(f"{root}/binary/instructions.rst").read().decode()
        index = archive.extractfile(f"{root}/appendix/index-instructions.rst").read().decode()
    ops, forms, memory, numeric = instruction_index(grammar, index)
    return Path(__file__).with_name("CoreInstructions.v").read_text() + f"""
Example indexed_memory : memory_ops = [{"; ".join(memory)}].
Proof. reflexivity. Qed.

Example indexed_numeric : numeric_ops = [{"; ".join(numeric)}].
Proof. reflexivity. Qed.

Definition indexed_opcodes := [{"; ".join(map(str, ops))}].
Definition indexed_forms := [{"; ".join(forms)}].

Theorem indexed_widths : matches_index indexed_forms.
Proof. intros bs limit. reflexivity. Qed.

Theorem indexed_immediates op :
  op < 256 ->
  (In op indexed_opcodes <-> exists bs limit n, immediate op bs limit = Some n /\\ n <= length bs).
Proof.
  exact (index_exact indexed_forms indexed_opcodes indexed_widths eq_refl op).
Qed.
"""


def stack_proof():
    # Coq checks the explicit rows by conversion without parsing pretty-printed terms.
    numeric = "; ".join(map(str, signatures()))
    memory = "; ".join(map(str, proof_table("memory_rows")))
    return Path(__file__).with_name("StackTyping.v").read_text() + f"""
Example shared_numeric :
  List.map constant_effect constants ++ List.map effect instructions = [:: {numeric}].
Proof. vm_compute. reflexivity. Qed.

Example shared_memory : List.map memory_row accesses = [:: {memory}].
Proof. vm_compute. reflexivity. Qed.
"""


def byte_list(data):
    return "[" + "; ".join(f"x{b:02x}" for b in data) + "]"


def shared_functions():
    # Check the same AnTT fixtures through the reference parser, the stream
    # scanner and the framed module, including typing failures.
    # Keep the translated checks lazy. vm_compute expands 2^64 in unary.
    cases = function_examples()
    expressions = ";\n    ".join(byte_list(code) for _, code in cases)
    binaries = ";\n    ".join(byte_list(single_function(127, code)) for _, code in cases)
    expected = "; ".join("Some true" if valid else "Some false" for valid, _ in cases)
    return f"""
From Coq Require Import Strings.Byte.
From Proof Require ModuleFraming.
Definition checked_example input :=
  match checked_module (bytes input) with
  | Some _ => Some true
  | None => option_map (fun _ => false) (ModuleValidation.decode UnicodeNames.utf8 (bytes input))
  end.
Example shared_functions :
  let inputs := [{expressions}] in
  let binaries := [{binaries}] in
  let expected := [{expected}] in
  let check := validate_expression FunctionTyping.example_context nil nil [T_i32] in
  List.map FunctionTyping.example inputs = expected /\\
  List.map check inputs = expected /\\
  List.map ModuleFraming.example_module inputs = List.map ModuleFraming.expected_sections inputs /\\
  List.map checked_example binaries = expected.
Proof. split; [vm_compute; reflexivity | repeat split]. Qed.
"""


def shared_contexts():
    # All names in these decoder.py cases are ASCII. The proof itself
    # quantifies over the name predicate.
    cases = context_cases
    conflicts = [
        cases.header + cases.small_section(2, b"\x01" + item) + cases.resource_section(section_id, element)
        for _, section_id, element, item, _, _ in cases.resources
    ]
    rejected = ";\n    ".join(map(byte_list, conflicts + cases.bad_globals))
    return f"""
Definition example_context input := decode UnicodeNames.utf8 (bytes input).
Example shared_contexts :
  let full := Decoded [(nil, nil)] [([101;110;118], [102], Func 0)]
    [(0, (nil, nil))] (Some (Table 1 None)) (Some (Memory 1 None))
    [(127, false, 65, [0])] [(nil, [(16, [0])])] in
  let mixed := Decoded nil [(nil,nil,Global 127 true); (nil,nil,Memory 0 None);
    (nil,nil,Global 126 false)] nil None None [(126, true, 35, [129;0])] nil in
  let numeric := [(127,false,65,[255;127]); (126,true,66,[0]);
    (125,false,67,[11;0;0;128]); (124,true,68,[1;0;0;0;0;0;248;127])] in
  let rejected := [{rejected}] in
  example_context {byte_list(cases.whole)} = Some full /\\
  example_context {byte_list(cases.padded_whole)} = Some full /\\
  example_context {byte_list(cases.global_get)} = Some mixed /\\
  option_map variables (example_context {byte_list(cases.header + cases.small_section(6, cases.constants))}) =
    Some numeric /\\
  List.map example_context rejected = repeat None (length rejected).
Proof. repeat split. Qed.
"""


def linked_exports():
    # Project the four bindings before evaluating segments. Keep the
    # large unary word moduli in the global initializers unevaluated.
    cases = context_cases
    trap, returned, ended = cases.start_cases
    writers = ";\n    ".join(map(byte_list, [cases.indirect_writer, *cases.missing_imports]))
    return Path(__file__).with_name("LinkedExports.v").read_text() + f"""
Example shared_reexports :
  let provider := {byte_list(cases.origin)} in
  let writers := [{writers}] in
  match decode_named [100] provider, decode_named [97] provider, decode_named [98] {byte_list(cases.relay)} with
  | Some d, Some a, Some b =>
    match replay [] [d;a;b] (State [] [] []) with
    | Some (env, _) => map (example_imports env) writers
    | None => []
    end
  | _, _, _ => []
  end = [Some (Some ([(1,0)], [1], [1], [1])); Some None; Some None; Some None].
Proof. lazy. reflexivity. Qed.

Example shared_imported_start :
  let b := {byte_list(cases.start_relay)} in
  let c := {byte_list(cases.imported_start)} in
  let check := fun a first second changes last how =>
    start_example a b c = Some (0,1) /\\ start_modules a b c first second changes last how in
  let write := fun n => [BI_const (int_value n); BI_set_global 0] in
  let prefix := write 1%Z ++ [BI_nop] ++ write 42%Z in
  let changed := [(0,int_value 1%Z); (0,int_value 42%Z)] in
  check {byte_list(trap)} [] [BI_nop; BI_unreachable; BI_return] [] 0%Z Instantiation.Trapped /\\
  check {byte_list(returned)} [BI_unreachable] [BI_nop; BI_nop; BI_return; BI_unreachable]
    [] 0%Z Instantiation.Finished /\\
  check {byte_list(ended)} [BI_unreachable] [BI_nop] [] 0%Z Instantiation.Finished /\\
  check {byte_list(cases.write_trap)} [] (prefix ++ [BI_unreachable] ++ write 7%Z)
    changed 42%Z Instantiation.Trapped /\\
  check {byte_list(cases.write_return)} [BI_unreachable] (prefix ++ [BI_return] ++ write 7%Z)
    changed 42%Z Instantiation.Finished.
Proof.
  repeat split; try reflexivity.
  all: try eapply write_invocation.
  all: unfold start_writes; do 3 eexists; split; [reflexivity|].
  all: first [apply end_writes; reflexivity |
      eapply write_global; [reflexivity|reflexivity|reflexivity|];
      apply skip_nop; eapply write_global; [reflexivity|reflexivity|reflexivity|];
      apply end_writes; reflexivity].
Qed.
"""


def call_example():
    cases = context_cases
    source = Path(__file__).with_name("CallExample.v").read_text()
    for indirect in (False, True):
        mode = str(indirect).lower()
        source += f"""
Example shared_call_{mode} :
  let caller := {byte_list(cases.calling_start(indirect))} in
  call_effect {mode} false {byte_list(cases.updating_provider(False))} caller /\\
  call_effect {mode} true {byte_list(cases.updating_provider(True))} caller.
Proof. split; apply run_linked_call; reflexivity. Qed.
"""
    return source


def shared_sections():
    cases = context_cases
    rejected = ";\n    ".join(map(byte_list, cases.bad_sections))
    return f"""
(* Check the complete assembly rule with the same modules as decoder.py.
   The names are ASCII. Data bytes, including 0xff, are opaque. *)
Definition extra_fields input :=
  option_map snd (decode UnicodeNames.utf8 (bytes input)).
Example shared_sections :
  let local := Extra [([102],0,1)] (Some 1) [(0,65,[0],[1])] [(0,65,[0],[72;105])] in
  let linked := Extra [([102],0,0); ([116],1,0); ([109],2,0); ([103],3,1)]
    (Some 0) [(0,35,[0],[0])] [(0,35,[0],[0;255])] in
  let rejected := [{rejected}] in
  extra_fields {byte_list(cases.whole)} = Some local /\\
  extra_fields {byte_list(cases.padded_whole)} = Some local /\\
  extra_fields {byte_list(cases.imported_context)} = Some linked /\\
  List.map extra_fields rejected = repeat None (length rejected).
Proof. repeat split. Qed.
"""


def check_context(summary):
    # coqchk accepts admitted proofs. Inspect its complete context too,
    # including dependencies which the command theorem doesn't use.
    _, theory, axioms, types, recursion, positivity = map(str.strip, summary.split("* "))
    if (theory != "Theory: Set is predicative" or
            types != "Constants/Inductives relying on type-in-type: <none>" or
            recursion != "Constants/Inductives relying on unsafe (co)fixpoints: <none>" or
            positivity != "Inductives whose positivity is assumed: <none>"):
        raise ValueError(f"Unexpected Coq kernel assumptions:\n{summary}")
    allowed = {
        "Coq.Logic.Classical_Prop.classic",
        "Coq.Logic.FunctionalExtensionality.functional_extensionality_dep",
        "Coq.Reals.ClassicalDedekindReals.sig_forall_dec",
        "Coq.Reals.ClassicalDedekindReals.sig_not_dec",
        "Coq.Logic.ProofIrrelevance.proof_irrelevance",
        "Coq.Logic.Eqdep.Eq_rect_eq.eq_rect_eq",
        "compcert.x86_64.Archi.win64",
        "Wasm.type_progress.host_application_exists",
    }
    for width in (32, 64):
        for suffix in ("", "0", "1"):
            allowed.add(f"Wasm.numerics.Wasm_float.Float{width}.ltac_gen_subproof{suffix}")
    header, *names = axioms.split()
    if header != "Axioms:" or not names or set(names) - allowed:
        raise ValueError(f"Unexpected Coq axioms: {set(names) - allowed}")


def check_command_assumptions(theorem, report):
    # Print Assumptions reports only the transitive dependencies of this theorem.
    allowed = {
        "Classical_Prop.classic",
        "FunctionalExtensionality.functional_extensionality_dep",
        "ClassicalDedekindReals.sig_forall_dec",
        "ClassicalDedekindReals.sig_not_dec",
    }
    header, *entries = report.strip().splitlines()
    if header != "Axioms:" or not entries or any(
            line.partition(" : ")[0] not in allowed for line in entries):
        raise ValueError(f"Unexpected assumptions for {theorem}:\n{report}")


def audit_commands(work, paths):
    # Keep these reports separate from the parallel build, one axiom per line.
    for theorem in ("RuntimeCorrectness.from_prepared", "FuelReplay.minimum", "FuelReplay.all_limits"):
        (work / "Assumptions.v").write_text(
            f"From Proof Require {theorem.split('.')[0]}.\n"
            "Set Printing Width 10000.\n"
            f"Print Assumptions {theorem}.\n")
        report = subprocess.check_output(["coqtop", "-q", "-batch", *paths, "-l", "Assumptions.v"],
                                         cwd=work, text=True)
        print(theorem, report, sep="\n")
        check_command_assumptions(theorem, report)


def prove(work, archives=None):
    # Load only regular .v files from the required theory directories.
    theories = {
        f"WasmCert-Rocq-{REV}/theories": "Wasm",
        "parseque-0.2.1/src": "parseque",
        "CompCert-3.12/lib": "compcert.lib",
        "CompCert-3.12/common": "compcert.common",
        "CompCert-3.12/x86_64": "compcert.x86_64",
    }
    paths = ["-Q", "proof", "Proof"]
    for folder, name in theories.items():
        (work / folder).mkdir(parents=True)
        paths.extend(["-Q" if name == "parseque" else "-R", folder, name])

    files = []
    for repo, rev, digest in [
        ("WasmCert/WasmCert-Rocq", REV, SHA256),
        ("coq-community/parseque", "v0.2.1",
         "9ab8866df3c119bc9e638948c4c788fbf4c916aeb2f20a7248b402052b59c9d4"),
        ("AbsInt/CompCert", "v3.12",
         "ebd1d1f281995ed874736b20f178361120fe1df59dda9bf4be431fab864cf7d4"),
    ]:
        with source(repo, rev, digest, archive_file(archives, repo, rev)) as archive:
            for member in archive:
                path = Path(member.name)
                if not member.isfile() or path.suffix != ".v" or str(path.parent) not in theories:
                    continue
                (work / path).write_bytes(archive.extractfile(member).read())
                # Optional interpreter and processor builtins use unrelated libraries.
                if not path.name.endswith("_itree.v") and path.name != "Builtins.v":
                    files.append(str(path))

    (work / "proof").mkdir()
    proofs = {
        "IndexDecoding": index_proof(),
        "StackTyping": stack_proof(),
        "FunctionTyping": Path(__file__).with_name("FunctionTyping.v").read_text(),
        "TypingBridge": bridge_proof(),
        "FunctionBridge": function_bridge(),
        "BodyStream": stream_proof(),
        "UnicodeNames": unicode_names(),
        "IntegerFields": Path(__file__).with_name("IntegerFields.v").read_text(),
        "CodeSection": section_proof(),
        "FunctionSections": function_sections(),
        "ModuleFraming": framing_proof(),
        "ContextDecoding": context_proof(),
        "ModuleContext": module_context(),
        "ModuleValidation": module_validation(),
        "ModuleCompleteness": Path(__file__).with_name("ModuleCompleteness.v").read_text(),
        "SectionPayloads": Path(__file__).with_name("SectionPayloads.v").read_text(),
        "ModuleEncoding": Path(__file__).with_name("ModuleEncoding.v").read_text(),
        "ImportResolution": import_resolution(),
        "SegmentPlacement": segment_placement(),
        "OffsetEvaluation": offset_evaluation(),
        "Instantiation": instantiation(),
        "GlobalValues": Path(__file__).with_name("GlobalValues.v").read_text(),
        "StoreViews": store_views(),
        "SharedStore": Path(__file__).with_name("SharedStore.v").read_text(),
        "LinkedStores": Path(__file__).with_name("LinkedStores.v").read_text(),
        "GlobalWrites": Path(__file__).with_name("GlobalWrites.v").read_text(),
        "MemoryWrites": Path(__file__).with_name("MemoryWrites.v").read_text(),
        "MemoryLoads": memory_loads(),
        "MemoryGrowth": Path(__file__).with_name("MemoryGrowth.v").read_text(),
        "Truncation": truncation(),
        "MemoryExecution": Path(__file__).with_name("MemoryExecution.v").read_text(),
        "TruncationBits": truncation_bits(),
        "HostExecution": host_execution(),
        "StoreEffects": store_effects(),
        "ControlExecution": Path(__file__).with_name("ControlExecution.v").read_text(),
        "LocalValues": local_values(),
        "ControlTargets": control_targets(),
        "FrameSteps": frame_steps(),
        "NumericSteps": numeric_steps(),
        "IntegerSteps": Path(__file__).with_name("IntegerSteps.v").read_text(),
        "FloatSteps": Path(__file__).with_name("FloatSteps.v").read_text(),
        "FloatArithmetic": Path(__file__).with_name("FloatArithmetic.v").read_text(),
        "MeteredCalls": metered_calls(),
        "StateAccess": Path(__file__).with_name("StateAccess.v").read_text(),
        "LoadBytes": load_bytes(),
        "EntryExecution": entry_execution(),
        "IntegerBridge": integer_bridge(),
        "CallDispatch": Path(__file__).with_name("CallDispatch.v").read_text(),
        "FunctionExecution": Path(__file__).with_name("FunctionExecution.v").read_text(),
        "NumericExecution": Path(__file__).with_name("NumericExecution.v").read_text(),
        "FrameExecution": Path(__file__).with_name("FrameExecution.v").read_text(),
        "CoreNumbers": Path(__file__).with_name("CoreNumbers.v").read_text(),
        "StateExecution": Path(__file__).with_name("StateExecution.v").read_text(),
        "Reference": Path(__file__).with_name("Reference.v").read_text(),
        "StructuredExecution": Path(__file__).with_name("StructuredExecution.v").read_text(),
        "CallExecution": Path(__file__).with_name("CallExecution.v").read_text(),
        "ModuleExecution": Path(__file__).with_name("ModuleExecution.v").read_text(),
        "ModuleUniqueness": Path(__file__).with_name("ModuleUniqueness.v").read_text(),
        "Initialization": initialization(),
        "CallSequence": Path(__file__).with_name("CallSequence.v").read_text(),
        "Requests": requests(),
        "LinkedExports": linked_exports(),
        "LinkedExecution": Path(__file__).with_name("LinkedExecution.v").read_text(),
        "RuntimeImports": runtime_imports(),
        "LinkedAllocation": Path(__file__).with_name("LinkedAllocation.v").read_text(),
        "LinkedMetadata": Path(__file__).with_name("LinkedMetadata.v").read_text(),
        "LinkedBindings": Path(__file__).with_name("LinkedBindings.v").read_text(),
        "LinkedPrograms": Path(__file__).with_name("LinkedPrograms.v").read_text(),
        "LinkedPlacement": Path(__file__).with_name("LinkedPlacement.v").read_text(),
        "LinkedStartup": linked_startup(),
        "LinkedRequests": linked_requests(),
        "CoreInstructions": core_instructions(archives),
        "CoreFunctions": Path(__file__).with_name("CoreFunctions.v").read_text(),
        "CoreInitializers": Path(__file__).with_name("CoreInitializers.v").read_text(),
        "CoreSections": Path(__file__).with_name("CoreSections.v").read_text(),
        "CoreModule": Path(__file__).with_name("CoreModule.v").read_text(),
        "LibraryNames": library_names(),
        "CheckedModule": checked_module(),
        "BindingSafety": Path(__file__).with_name("BindingSafety.v").read_text(),
        "CapabilitySafety": Path(__file__).with_name("CapabilitySafety.v").read_text(),
        "GuestTransitions": Path(__file__).with_name("GuestTransitions.v").read_text(),
        "MachineTrace": machine_trace(),
        "RuntimeCycle": runtime_cycle(),
        "RuntimeFloat": runtime_float(),
        "RuntimeOperands": runtime_operands(),
        "RuntimeMemory": runtime_memory(),
        "RuntimeControl": runtime_control(),
        "RuntimeInstruction": runtime_instruction(),
        "MixedExecution": Path(__file__).with_name("MixedExecution.v").read_text(),
        "HostHistory": Path(__file__).with_name("HostHistory.v").read_text(),
        "CombinedStore": Path(__file__).with_name("CombinedStore.v").read_text(),
        "MixedCalls": Path(__file__).with_name("MixedCalls.v").read_text(),
        "MixedTables": Path(__file__).with_name("MixedTables.v").read_text(),
        "MixedData": Path(__file__).with_name("MixedData.v").read_text(),
        "MixedImports": Path(__file__).with_name("MixedImports.v").read_text(),
        "MixedLinking": Path(__file__).with_name("MixedLinking.v").read_text(),
        "MixedAllocation": Path(__file__).with_name("MixedAllocation.v").read_text(),
        "MixedBatch": Path(__file__).with_name("MixedBatch.v").read_text(),
        "ReadIsolation": Path(__file__).with_name("ReadIsolation.v").read_text(),
        "Command": command_proof(),
        "RuntimeBatch": Path(__file__).with_name("RuntimeBatch.v").read_text(),
        "RuntimeCorrectness": Path(__file__).with_name("RuntimeCorrectness.v").read_text(),
        "FuelReplay": Path(__file__).with_name("FuelReplay.v").read_text(),
        "CallExample": call_example(),
    }
    for name, text in proofs.items():
        path = f"proof/{name}.v"
        (work / path).write_text(text)
        files.append(path)
    subprocess.run(["coq_makefile", "-docroot", "Wasm", *paths, *files,
                    "-arg", "-w", "-arg", "-notation-overridden,-abstract-large-number",
                    "-o", "Makefile"], cwd=work, check=True)
    subprocess.run(["make", "-j2", *[f"proof/{p}.vo" for p in proofs]], cwd=work, check=True)
    audit = subprocess.run(["coqchk", "-silent", "-o", *paths, *[f"Proof.{p}" for p in proofs]],
                           cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(audit.stdout)
    audit.check_returncode()
    check_context(audit.stdout)
    audit_commands(work, paths)
    print("Checked all 256 immediate rules and the numeric and memory opcodes against Core 1.0")
    print("Checked 159 non-control and 11 control instruction typing rules and whole-function typing")
    print("Checked AnTT module framing, imports, tables, memories, globals and function validation")
    print("Checked exports, start, element and data sections against WasmCert module validation")
    print("Checked acceptance and rejection against the Core byte grammar and WasmCert typing")
    print("Checked projected import resolution, segment placement, ordered writes and a startup trap")
    print("Checked global values, sparse memory reads and shared table entries before startup")
    print("Checked loads, Core sign extension, growth, local updates, structured control and calls")
    print("Checked mixed guest and byte-host closures, nested calls and live fuel cuts")
    print("Checked the runtime loop for provider and main starts and every public request")
    print("Checked unique batch reports, host permissions and resource limits from supplied bytes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archives", type=Path,
                        help="read all pinned REPOSITORY-REVISION.tar.gz archives locally; never download")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        prove(Path(tmp), args.archives)
