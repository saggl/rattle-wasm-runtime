# SPDX-License-Identifier: Apache-2.0
"""Check native decoding and execution with the pinned processor model."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
import tempfile

from lean_bytes import lean_bytes
from lean_proof import argument_cases, batch, check_assumptions, definitions, leb_rules
from replay import check_exported
from processor_model import baseline, extension


ROOT = Path(__file__).resolve().parents[1]
THEOREMS = ["argumentsDecoded", "relocationDecoded", "ProcessorRun.run_loaded", "ProcessorRun.run_inside", "ProcessorRun.runM_memory",
            "ProcessorArguments.result", "ProcessorArguments.traced", "ProcessorRelocate.result", "ProcessorRelocate.traced",
            "ProcessorResolution.result", "ProcessorResolution.resolves",
            "ProcessorResolution.traced", "ProcessorResolution.traced_resolves",
            "ProcessorGlobal.result", "ProcessorGlobal.reads",
            "ProcessorGlobal.traced", "ProcessorGlobal.traced_reads",
            "ProcessorCall.enters", "ProcessorCall.resumes",
            "ProcessorCall.entry_stack", "ProcessorCall.resume_stack",
            "ProcessorSlots.result", "ProcessorSlots.growth",
            "ProcessorSlots.resumes", "ProcessorSlots.resumed_growth",
            "ProcessorSlots.enters", "ProcessorSlots.wanted_size",
            "ProcessorSlots.enters_growth", "ProcessorSlots.growth_wanted_size",
            "ProcessorSlots.entry_stack", "ProcessorSlots.growth_stack",
            "ProcessorSlots.growth_count", "ProcessorSlots.returned_inputs",
            "ProcessorSlots.returned_growth", "ProcessorSlots.resumes_saved", "ProcessorSlots.growth_byte",
            "ProcessorResize.rejects", "ProcessorResizeEnter.enters",
            "ProcessorHeap.result", "ProcessorHeap.bin_spec", "ProcessorHeap.metadata", "ProcessorHeap.metadata_congr", "ProcessorResizeHeap.result",
            "ProcessorResizeOrAbort.enters", "ProcessorResizeOrAbort.resumes", "ProcessorResizeOrAbort.entry_register", "ProcessorResizeOrAbort.entry_sp", "ProcessorResizeOrAbort.entry_memory", "ProcessorResizeOrAbort.entry_return", "ProcessorResizeOrAbort.entry_outer_return", "ProcessorResizeOrAbort.entry_loaded",
            "ProcessorResizeOrAbortAllocate.result", "ProcessorSlotsAllocate.allocated", "ProcessorSlotsAllocate.result", "ProcessorSlotsAllocate.final_words", "ProcessorCopy.result", "ProcessorCopy.memory_spec", "ProcessorCopyReturn.result", "ProcessorCopyFinish.result", "ProcessorCopySelect.result", "ProcessorCloneEnter.enters", "ProcessorCloneEnter.stack", "ProcessorCloneEnter.loaded_image", "ProcessorCloneEnter.image_preserved", "ProcessorCloneImages.allocation_images", "ProcessorCloneImages.wrapper_image", "ProcessorCloneImages.inner_image", "ProcessorCloneMetadata.word_preserved", "ProcessorCloneMetadata.metadata", "ProcessorCloneReserve.result", "ProcessorCloneResume.result", "ProcessorCloneReserve.stack", "ProcessorCloneReserve.loaded_image", "ProcessorCloneResume.zero", "ProcessorCloneZero.exact_state", "ProcessorCloneZero.restores", "ProcessorCloneZero.result", "ProcessorConstant.exists_run", "ProcessorConstant.result", "ProcessorConstant.input_preserved", "ProcessorLeb128.exists_run", "ProcessorLeb128.result", "ProcessorLeb128.u32_result", "ProcessorLeb128.input_preserved"]
BYTE_THEOREMS = [f"ProcessorByte.{name}" for name in ("decoded", "rejects", "cmp_effect", "test_effect")]
MOVUPS_THEOREMS = [f"ProcessorMovups.{name}" for name in
                   ("decoded", "rejects", "load_effect", "store_effect", "register_effect")]
VMOVUPS_THEOREMS = [f"ProcessorVmovups.{name}" for name in
                    ("decoded", "rejects", "load_effect", "store_effect", "register_effect")]
VANDPS_THEOREMS = [f"ProcessorVandps.{name}" for name in
                   ("decoded", "rejects", "memory_effect", "register_effect")]
DIV32_THEOREMS = [f"ProcessorDiv32.{name}" for name in ("decoded", "rejects", "effect", "bound_exact")]
TZCNT_THEOREMS = [f"ProcessorTzcnt.{name}" for name in ("decoded", "rejects", "register_effect", "memory_effect")]
MOVMSKPD_THEOREMS = [f"ProcessorMovmskpd.{name}" for name in ("decoded", "rejects", "effect")]
LZCNT_THEOREMS = [f"ProcessorLzcnt.{name}" for name in ("decoded", "rejects", "register_effect", "memory_effect")]
UNARY_THEOREMS = ["ProcessorUnary.result"]
DIVISION32_THEOREMS = ["ProcessorDivision32.result"]
DIVISION64_THEOREMS = ["ProcessorDivision64.result"]
COMPARISON_THEOREMS = ["ProcessorComparison.result"]


def integer_specification(namespace):
    """Share the runtime's arithmetic helpers and current AnTT equations."""
    source = (ROOT / "lean/Integer.lean").read_text()
    if source.count("-- Begin AnTT equations\n") != 1:
        raise ValueError("Missing or duplicate integer specification marker")
    prelude = source.split("-- Begin AnTT equations\n")[0]
    prelude = prelude.replace("namespace Integer", f"namespace {namespace}").replace("private def", "def")
    return prelude + definitions() + f"\nend {namespace}\n"


def constant_sources():
    """Use the ELF-matched signed-constant bytes and current AnTT equations."""
    sources = {"RuntimeConstant": integer_specification("RuntimeConstant")}
    for module in ("ProcessorDecoder", "ProcessorConstantSpec", "ProcessorConstantMachine", "ProcessorConstantBlocks",
                   "ProcessorConstantState", "ProcessorConstant"):
        sources[module] = (ROOT / f"tests/{module}.lean").read_text()
    source = sources["ProcessorConstantMachine"]
    if source.count("-- INPUTS\n") != 1:
        raise ValueError("Missing or duplicate signed-constant proof marker")
    data = lean_bytes((ROOT / "lean/Constant.lean").read_text(), "code")
    sources["ProcessorConstantMachine"] = source.replace("-- INPUTS",
        f"def bs : List Byte := [{', '.join(map(str, data))}].map (BitVec.ofNat 8)")
    return sources


def leb128_sources():
    """Use the ELF-matched unsigned decoder bytes and current AnTT equations."""
    specification = ("-- SPDX-License-Identifier: Apache-2.0\nnamespace RuntimeLeb128\n"
                     "def ltb (a b : Nat) : Bool := decide (a < b)\nopen List (drop)\n")
    sources = {"RuntimeLeb128": specification + leb_rules() + "\nend RuntimeLeb128\n"}
    for module in ("ProcessorLeb128Machine", "ProcessorLeb128Blocks", "ProcessorLeb128Spec",
                   "ProcessorLeb128State", "ProcessorLeb128Memory", "ProcessorLeb128Flow", "ProcessorLeb128"):
        sources[module] = (ROOT / f"tests/{module}.lean").read_text()
    source = sources["ProcessorLeb128Machine"]
    if source.count("-- INPUTS\n") != 1:
        raise ValueError("Missing or duplicate unsigned-decoder proof marker")
    data = lean_bytes((ROOT / "lean/Leb128.lean").read_text(), "code")
    sources["ProcessorLeb128Machine"] = source.replace("-- INPUTS",
        f"def bs : List Byte := [{', '.join(map(str, data))}].map (BitVec.ofNat 8)")
    return sources


def immediate_sources():
    """Use the ELF-matched interpreter immediate-argument block."""
    sources = {module: (ROOT / f"tests/{module}.lean").read_text()
               for module in ("ProcessorImmediateMachine", "ProcessorImmediateBlocks",
                              "ProcessorImmediateState", "ProcessorImmediateResume", "ProcessorImmediate")}
    source = sources["ProcessorImmediateMachine"]
    if source.count("-- INPUTS\n") != 1:
        raise ValueError("Missing or duplicate immediate-argument proof marker")
    data = lean_bytes((ROOT / "lean/InstructionCode.lean").read_text(), "immediateCode")
    sources["ProcessorImmediateMachine"] = source.replace("-- INPUTS",
        f"def bs : List Byte := [{', '.join(map(str, data))}].map (BitVec.ofNat 8)")
    return sources


def argument_sources():
    """Share the current AnTT argument equations with the processor and Sail proofs."""
    source = (ROOT / "tests/ProcessorArguments.lean").read_text()
    if source.count("-- ARGUMENT SPECIFICATION\n") != 1:
        raise ValueError("Missing or duplicate argument specification marker")
    return {"ProcessorArguments": source.replace("-- ARGUMENT SPECIFICATION", argument_cases())}


def lookup_sources():
    """Share the native function-address/global-read bytes and AnTT equations."""
    sources = {}
    specification = batch()
    for module, literal, name, marker, end in [
        ("ProcessorResolution", "addressCode", "address", "FUNCTION ADDRESS", "\ndef read_global"),
        ("ProcessorGlobal", "readCode", "globalRead", "GLOBAL READ", "\ndef requests"),
    ]:
        source = (ROOT / f"tests/{module}.lean").read_text()
        marker = f"-- {marker} SPECIFICATION"
        if source.count("-- INPUTS\n") != 1 or source.count(marker + "\n") != 1:
            raise ValueError(f"Missing or duplicate {module} proof marker")
        if specification.count(end) != 1:
            raise ValueError(f"Missing or duplicate {module} specification boundary")
        data = lean_bytes((ROOT / "lean/Resolution.lean").read_text(), literal)
        sources[module] = (
            source.replace("-- INPUTS", f"def {name} : List Nat := [{', '.join(map(str, data))}]")
            .replace(marker, specification.split(end)[0].strip()))
    return sources


def relocation_sources():
    """Share the checked byte lists and unchanged relocation specification."""
    literals = []
    for module, name in [("Arguments", "arguments"), ("Relocate", "relocation")]:
        data = lean_bytes((ROOT / f"lean/{module}.lean").read_text(), "code")
        literals.append(f"def {name} : List Nat := [{', '.join(map(str, data))}]")
    source = (ROOT / "tests/Processor.lean").read_text()
    if source.count("-- INPUTS\n") != 1:
        raise ValueError("Missing or duplicate processor input marker")
    sources = {"Processor": source.replace("-- INPUTS\n", "\n".join(literals) + "\n")}
    for module in ["ProcessorRun", "ProcessorMemory", "ProcessorRelocate"]:
        sources[module] = (ROOT / f"tests/{module}.lean").read_text()
    # The pinned 4.15 specification uses deprecated tactic aliases in 4.34.
    sources["Relocate"] = "set_option linter.deprecated false\n" + (ROOT / "lean/Relocate.lean").read_text()
    return sources


def call_sources():
    """Use the exact call-boundary bytes also checked against the ELF."""
    source = (ROOT / "tests/ProcessorCall.lean").read_text()
    if source.count("-- INPUTS\n") != 1:
        raise ValueError("Missing or duplicate call-boundary proof marker")
    data = lean_bytes((ROOT / "lean/Resolution.lean").read_text(), "callCode")
    return {"ProcessorCall": source.replace("-- INPUTS",
        f"def bs : List Byte := [{', '.join(map(str, data))}].map (BitVec.ofNat 8)")}


def copy_sources():
    """Share the ELF-matched clone image with the copy and selector proofs."""
    source = (ROOT / "tests/ProcessorCopy.lean").read_text()
    if source.count("-- INPUTS\n") != 1:
        raise ValueError("Missing or duplicate scalar-copy proof marker")
    data = lean_bytes((ROOT / "lean/Clone.lean").read_text(), "code")
    return {"ProcessorCopy": source.replace("-- INPUTS",
        f"def bs : List Byte := [{', '.join(map(str, data))}].map (BitVec.ofNat 8)"),
            "ProcessorCopySelect": (ROOT / "tests/ProcessorCopySelect.lean").read_text(),
            "ProcessorCloneEnter": (ROOT / "tests/ProcessorCloneEnter.lean").read_text(),
            "ProcessorCloneImages": (ROOT / "tests/ProcessorCloneImages.lean").read_text(),
            "ProcessorCloneMetadata": (ROOT / "tests/ProcessorCloneMetadata.lean").read_text(),
            "ProcessorCloneReserve": (ROOT / "tests/ProcessorCloneReserve.lean").read_text(),
            "ProcessorCloneResume": (ROOT / "tests/ProcessorCloneResume.lean").read_text(),
            "ProcessorCloneZero": (ROOT / "tests/ProcessorCloneZero.lean").read_text()}


def vector_copy_sources():
    return {"ProcessorCopyVector": (ROOT / "tests/ProcessorCopyVector.lean").read_text()}


def large_copy_sources():
    return {name: (ROOT / f"tests/{name}.lean").read_text()
            for name in ("ProcessorCopyLarge", "ProcessorCopyLoopMachine", "ProcessorCopyLoop",
                         "ProcessorCopyWideMachine", "ProcessorCopyWideSpec", "ProcessorCopyWide", "ProcessorCopyWideBody")}


def copy_return_sources():
    return {name: (ROOT / f"tests/{name}.lean").read_text()
            for name in ("ProcessorCopyReturn", "ProcessorCopyFinish")}


def slots_sources():
    """Keep the complete add_slots bytes, including the unexecuted trap suffix."""
    source = (ROOT / "tests/ProcessorSlots.lean").read_text()
    if source.count("-- INPUTS\n") != 1:
        raise ValueError("Missing or duplicate slot-reservation proof marker")
    data = lean_bytes((ROOT / "lean/Clone.lean").read_text(), "slotsCode")
    return {"ProcessorSlots": source.replace("-- INPUTS",
        f"def bs : List Byte := [{', '.join(map(str, data))}].map (BitVec.ofNat 8)"),
            "ProcessorSlotsAllocate": (ROOT / "tests/ProcessorSlotsAllocate.lean").read_text()}


def resize_sources():
    """Use the complete allocator wrapper bytes checked against its ELF symbol."""
    source = (ROOT / "tests/ProcessorResizeMachine.lean").read_text()
    if source.count("-- INPUTS\n") != 1:
        raise ValueError("Missing or duplicate resize proof marker")
    data = lean_bytes((ROOT / "lean/Resize.lean").read_text(), "code")
    return {
        "ProcessorResizeMachine": source.replace("-- INPUTS",
            f"def bs : List Byte := [{', '.join(map(str, data))}].map (BitVec.ofNat 8)"),
        **{name: (ROOT / f"tests/{name}.lean").read_text()
           for name in ("ProcessorResize", "ProcessorResizeEnterMachine", "ProcessorResizeEnter")},
    }


def resize_wrapper_sources():
    """Share the full resize_or_abort image, including its unreachable trap suffix."""
    source = (ROOT / "tests/ProcessorResizeOrAbort.lean").read_text()
    if source.count("-- INPUTS\n") != 1:
        raise ValueError("Missing or duplicate resize wrapper proof marker")
    data = lean_bytes((ROOT / "lean/ResizeOrAbort.lean").read_text(), "code")
    return {"ProcessorResizeOrAbort": source.replace("-- INPUTS",
        f"def bs : List Byte := [{', '.join(map(str, data))}].map (BitVec.ofNat 8)"),
            "ProcessorResizeOrAbortAllocate": (ROOT / "tests/ProcessorResizeOrAbortAllocate.lean").read_text()}


def heap_sources():
    """Use the complete heap allocator image matched against the ELF."""
    source = (ROOT / "tests/ProcessorHeap.lean").read_text()
    if source.count("-- INPUTS\n") != 1:
        raise ValueError("Missing or duplicate heap proof marker")
    data = lean_bytes((ROOT / "lean/Heap.lean").read_text(), "code")
    return {"ProcessorHeap": source.replace("-- INPUTS",
        f"def bs : List Byte := [{', '.join(map(str, data))}].map (BitVec.ofNat 8)"),
            "ProcessorResizeHeap": (ROOT / "tests/ProcessorResizeHeap.lean").read_text()}


def unary_sources():
    """Use the bytes checked against the ELF and the current AnTT equations."""
    machine = (ROOT / "tests/ProcessorUnaryMachine.lean").read_text()
    specification = (ROOT / "tests/ProcessorUnarySpec.lean").read_text()
    if (machine.count("-- INPUTS\n") != 1 or
            specification.count("-- INTEGER SPECIFICATION\n") != 1):
        raise ValueError("Missing or duplicate unary proof marker")
    data = lean_bytes((ROOT / "lean/Unary.lean").read_text(), "code")
    # Share the arithmetic helpers with the original runtime specification.
    # The dedicated namespace exposes them to the independent correspondence.
    equations = integer_specification("RuntimeUnary")
    return {
        "ProcessorUnaryMachine": machine.replace("-- INPUTS",
            f"def bs : List Byte := [{', '.join(map(str, data))}].map (BitVec.ofNat 8)"),
        "ProcessorUnarySpec": specification.replace("-- INTEGER SPECIFICATION", equations),
        "ProcessorUnary": (ROOT / "tests/ProcessorUnary.lean").read_text(),
    }


def division_sources():
    """The two helpers share the current AnTT equations and arithmetic prelude."""
    specification = (ROOT / "tests/ProcessorDivisionSpec.lean").read_text()
    if specification.count("-- INTEGER SPECIFICATION\n") != 1:
        raise ValueError("Missing or duplicate division specification marker")
    sources = {"ProcessorDivisionSpec": specification.replace("-- INTEGER SPECIFICATION",
        integer_specification("RuntimeDivision"))}
    for bits in (32, 64):
        module = f"ProcessorDivision{bits}"
        machine = (ROOT / f"tests/{module}Machine.lean").read_text()
        if machine.count("-- INPUTS\n") != 1:
            raise ValueError(f"Missing or duplicate {module} proof marker")
        data = lean_bytes((ROOT / "lean/Division.lean").read_text(), f"code{bits}")
        sources[f"{module}Machine"] = machine.replace("-- INPUTS",
            f"def bs : List Byte := [{', '.join(map(str, data))}].map (BitVec.ofNat 8)")
        for suffix in ("Spec", ""):
            sources[f"{module}{suffix}"] = (ROOT / f"tests/{module}{suffix}.lean").read_text()
    return sources


def comparison_sources():
    machine = (ROOT / "tests/ProcessorComparisonMachine.lean").read_text()
    specification = (ROOT / "tests/ProcessorComparisonSpec.lean").read_text()
    if (machine.count("-- INPUTS\n") != 1 or
            specification.count("-- INTEGER SPECIFICATION\n") != 1):
        raise ValueError("Missing or duplicate comparison proof marker")
    data = lean_bytes((ROOT / "lean/Native.lean").read_text(), "code")
    return {
        "ProcessorComparisonMachine": machine.replace("-- INPUTS",
            f"def bs : List Byte := [{', '.join(map(str, data))}].map (BitVec.ofNat 8)"),
        "ProcessorComparisonSpec": specification.replace("-- INTEGER SPECIFICATION",
            integer_specification("RuntimeComparison")),
        "ProcessorComparison": (ROOT / "tests/ProcessorComparison.lean").read_text(),
    }


def coverage(extended=False):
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
    manifest = "processor_extended_coverage.tsv" if extended else "processor_coverage.tsv"
    for line in (ROOT / "tests" / manifest).read_text().splitlines():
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
    parser.add_argument("--extension", "--byte-extension", dest="extension", type=Path, help="cache for the pinned model plus reviewed processor patch")
    args = parser.parse_args()
    version = subprocess.check_output(["lean", "--version"], text=True)
    if not version.startswith("Lean (version 4.34.1,"):
        raise SystemExit(f"Expected Lean 4.34.1, got {version.strip()}")
    model = args.model.resolve()
    baseline(model)
    extended = bool(args.extension)
    if extended:
        model = extension(model, args.extension)
    targets = ["+Isa.LinkSound:olean", "+Isa.AbiLemmas:olean", "+Isa.Sym.Sound:olean", "+Isa.FnTerm:olean"]
    subprocess.run(["lake", "build", *targets], cwd=model, check=True)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        inventory, coverage_claims = coverage(extended)
        additions = [("ProcessorByte", BYTE_THEOREMS), ("ProcessorMovups", MOVUPS_THEOREMS),
                     ("ProcessorVmovups", VMOVUPS_THEOREMS), ("ProcessorVandps", VANDPS_THEOREMS),
                     ("ProcessorDiv32", DIV32_THEOREMS), ("ProcessorTzcnt", TZCNT_THEOREMS),
                     ("ProcessorMovmskpd", MOVMSKPD_THEOREMS),
                     ("ProcessorLzcnt", LZCNT_THEOREMS),
                     ("ProcessorUnaryMachine", []), ("ProcessorUnarySpec", []),
                     ("ProcessorUnary", UNARY_THEOREMS),
                     ("ProcessorDivisionSpec", []), ("ProcessorDivision32Machine", []), ("ProcessorDivision32Spec", []),
                     ("ProcessorDivision32", DIVISION32_THEOREMS),
                     ("ProcessorDivision64Machine", []), ("ProcessorDivision64Spec", []),
                     ("ProcessorDivision64", DIVISION64_THEOREMS),
                     ("ProcessorComparisonMachine", []), ("ProcessorComparisonSpec", []),
                     ("ProcessorComparison", COMPARISON_THEOREMS),
                     ("ProcessorCopyVector", ["ProcessorCopyVector.result", "ProcessorCopyVector.memory_spec"]),
                     ("ProcessorCopyLarge", ["ProcessorCopyLarge.result", "ProcessorCopyLarge.memory_spec",
                                             "ProcessorCopyLarge.prepare_run", "ProcessorCopyLarge.finish_run"]),
                     ("ProcessorCopyLoopMachine", ["ProcessorCopyLoopMachine.pair_registers", "ProcessorCopyLoopMachine.pair_memory",
                                                   "ProcessorCopyLoopMachine.pair_next", "ProcessorCopyLoopMachine.iterate_zero",
                                                   "ProcessorCopyLoopMachine.iterate_succ", "ProcessorCopyLoopMachine.iterate_run",
                                                   "ProcessorCopyLoopMachine.iterate_next"]),
                     ("ProcessorCopyLoop", ["ProcessorCopyLoop.iterate_memory", "ProcessorCopyLoop.result"]),
                     ("ProcessorCopyWideMachine", ["ProcessorCopyWideMachine.alignment_state", "ProcessorCopyWideMachine.setup_run",
                                                   "ProcessorCopyWideMachine.setup_index", "ProcessorCopyWideMachine.count_bounds"]),
                     ("ProcessorCopyWideSpec", ["ProcessorCopyWideSpec.memory"]),
                     ("ProcessorCopyWide", ["ProcessorCopyWide.result", "ProcessorCopyWide.run", "ProcessorCopyWide.loop_memory",
                                            "ProcessorCopyWide.memory_spec", "ProcessorCopyWide.loop_counter", "ProcessorCopyWide.output_memory"]),
                     ("ProcessorCopyBody", ["ProcessorCopyBody.result"]),
                     ("ProcessorCopyWideBody", ["ProcessorCopyWideBody.result"]),
                     ("ProcessorCloneWithin", ["ProcessorCloneWithin.result", "ProcessorCloneWithin.footprint",
                                               "ProcessorCloneWithin.byte_count_bounded"]),
                     ("ProcessorCloneWide", ["ProcessorCloneWide.result"]),
                     ("ProcessorCloneCapacity", ["ProcessorCloneCapacity.result"]),
                     ("ProcessorCloneAllocate", ["ProcessorCloneAllocate.reserve", "ProcessorCloneAllocate.saved_words",
                                                "ProcessorCloneAllocate.capacity_size", "ProcessorCloneAllocate.footprint",
                                                "ProcessorCloneAllocate.result"]),
                     ("ProcessorImmediateMachine", []), ("ProcessorImmediateBlocks", []),
                     ("ProcessorImmediateState", []), ("ProcessorImmediateResume", []),
                     ("ProcessorImmediate", ["ProcessorImmediate.result", "ProcessorImmediate.input_preserved"])] if extended else []
        theorems = [*THEOREMS, *coverage_claims, *[name for _, names in additions for name in names]]
        (work / "ProcessorCoverage.lean").write_text(inventory)
        for module, source in relocation_sources().items():
            (work / f"{module}.lean").write_text(source)
        for module, _ in additions:
            (work / f"{module}.lean").write_text((ROOT / f"tests/{module}.lean").read_text())
        if extended:
            for module, source in {**unary_sources(), **division_sources(), **comparison_sources(), **vector_copy_sources(), **large_copy_sources(), **immediate_sources()}.items():
                (work / f"{module}.lean").write_text(source)
        (work / "ProcessorSuite.lean").write_text(
            "import ProcessorArguments\nimport ProcessorRelocate\nimport ProcessorResolution\nimport ProcessorGlobal\nimport ProcessorCall\nimport ProcessorSlots\nimport ProcessorResize\nimport ProcessorResizeEnter\nimport ProcessorHeap\nimport ProcessorResizeHeap\nimport ProcessorResizeOrAbortAllocate\nimport ProcessorSlotsAllocate\nimport ProcessorCopy\nimport ProcessorCopySelect\nimport ProcessorCloneEnter\nimport ProcessorCloneImages\nimport ProcessorCloneMetadata\nimport ProcessorCloneReserve\nimport ProcessorCloneResume\nimport ProcessorCloneZero\nimport ProcessorCopyReturn\nimport ProcessorCopyFinish\nimport ProcessorCoverage\nimport ProcessorConstant\nimport ProcessorLeb128\n" +
            "".join(f"import {module}\n" for module, _ in additions))
        for module, source in argument_sources().items():
            (work / f"{module}.lean").write_text(source)
        for module, source in {**lookup_sources(), **call_sources(), **slots_sources(), **resize_sources(), **heap_sources(), **resize_wrapper_sources(), **copy_sources(), **copy_return_sources(), **constant_sources(), **leb128_sources()}.items():
            (work / f"{module}.lean").write_text(source)
        env = {**os.environ, "LEAN_PATH": os.pathsep.join([tmp, str(model / ".lake/build/lib/lean")])}
        lean = ["lean", "-DwarningAsError=true", f"--root={work}"]
        # Recheck the unchanged 4.15 specification with 4.34. Only deprecated
        # tactic aliases in that source are exempt from the warning check.
        subprocess.run([*lean, "-o", work / "Relocate.olean",
                        work / "Relocate.lean"], env=env, check=True)
        for module, claims in [("Processor", ["relocationDecoded", "argumentsDecoded"]),
                               ("ProcessorRun", ["ProcessorRun.run_loaded", "ProcessorRun.run_inside", "ProcessorRun.runM_memory"]),
                               ("ProcessorArguments", ["ProcessorArguments.traced", "ProcessorArguments.result"]),
                               ("ProcessorMemory", []),
                               ("ProcessorRelocate", ["ProcessorRelocate.traced", "ProcessorRelocate.result"]),
                               ("ProcessorResolution", ["ProcessorResolution.traced", "ProcessorResolution.traced_resolves",
                                                        "ProcessorResolution.result", "ProcessorResolution.resolves"]),
                               ("ProcessorGlobal", ["ProcessorGlobal.result", "ProcessorGlobal.traced",
                                                    "ProcessorGlobal.traced_reads", "ProcessorGlobal.reads"]),
                               ("ProcessorCall", ["ProcessorCall.enters", "ProcessorCall.resumes",
                                                  "ProcessorCall.entry_stack", "ProcessorCall.resume_stack"]),
                               ("ProcessorSlots", ["ProcessorSlots.result", "ProcessorSlots.growth",
                                                   "ProcessorSlots.resumes", "ProcessorSlots.resumed_growth",
                                                   "ProcessorSlots.enters", "ProcessorSlots.wanted_size",
                                                   "ProcessorSlots.enters_growth", "ProcessorSlots.growth_wanted_size",
                                                   "ProcessorSlots.entry_stack", "ProcessorSlots.growth_stack",
                                                   "ProcessorSlots.growth_count", "ProcessorSlots.returned_inputs",
                                                   "ProcessorSlots.returned_growth", "ProcessorSlots.resumes_saved", "ProcessorSlots.growth_byte"]),
                               ("ProcessorResizeMachine", []),
                               ("ProcessorResize", ["ProcessorResize.rejects"]),
                               ("ProcessorResizeEnterMachine", []),
                               ("ProcessorResizeEnter", ["ProcessorResizeEnter.enters"]),
                               ("ProcessorHeap", ["ProcessorHeap.result", "ProcessorHeap.bin_spec", "ProcessorHeap.metadata", "ProcessorHeap.metadata_congr"]),
                               ("ProcessorResizeHeap", ["ProcessorResizeHeap.result"]),
                               ("ProcessorResizeOrAbort", ['ProcessorResizeOrAbort.enters', 'ProcessorResizeOrAbort.resumes', 'ProcessorResizeOrAbort.entry_register', 'ProcessorResizeOrAbort.entry_sp', 'ProcessorResizeOrAbort.entry_memory', 'ProcessorResizeOrAbort.entry_return', 'ProcessorResizeOrAbort.entry_outer_return', 'ProcessorResizeOrAbort.entry_loaded']),
                               ("ProcessorResizeOrAbortAllocate", ["ProcessorResizeOrAbortAllocate.result"]),
                               ("ProcessorSlotsAllocate", ["ProcessorSlotsAllocate.allocated", "ProcessorSlotsAllocate.result", "ProcessorSlotsAllocate.final_words"]),
                               ("ProcessorCopy", ["ProcessorCopy.result", "ProcessorCopy.memory_spec"]),
                               ("ProcessorCopySelect", ["ProcessorCopySelect.result"]),
                               ("ProcessorCloneEnter", ["ProcessorCloneEnter.enters", "ProcessorCloneEnter.stack", "ProcessorCloneEnter.loaded_image", "ProcessorCloneEnter.image_preserved"]),
                               ("ProcessorCloneImages", ["ProcessorCloneImages.allocation_images", "ProcessorCloneImages.wrapper_image", "ProcessorCloneImages.inner_image"]),
                               ("ProcessorCloneMetadata", ["ProcessorCloneMetadata.word_preserved", "ProcessorCloneMetadata.metadata"]),
                               ("ProcessorCloneReserve", ["ProcessorCloneReserve.result", "ProcessorCloneReserve.stack", "ProcessorCloneReserve.loaded_image"]),
                               ("ProcessorCloneResume", ["ProcessorCloneResume.result", "ProcessorCloneResume.zero"]),
                               ("ProcessorCopyReturn", ["ProcessorCopyReturn.result"]),
                               ("ProcessorCopyFinish", ["ProcessorCopyFinish.result"]),
                               ("ProcessorCloneZero", ["ProcessorCloneZero.exact_state", "ProcessorCloneZero.restores", "ProcessorCloneZero.result"]),
                               ("ProcessorDecoder", []),
                               ("RuntimeConstant", []),
                               ("ProcessorConstantSpec", []),
                               ("ProcessorConstantMachine", []),
                               ("ProcessorConstantBlocks", []),
                               ("ProcessorConstantState", []),
                               ("ProcessorConstant", ["ProcessorConstant.exists_run", "ProcessorConstant.result", "ProcessorConstant.input_preserved"]),
                               ("RuntimeLeb128", []),
                               ("ProcessorLeb128Machine", []),
                               ("ProcessorLeb128Blocks", []),
                               ("ProcessorLeb128Spec", []),
                               ("ProcessorLeb128State", []),
                               ("ProcessorLeb128Memory", []),
                               ("ProcessorLeb128Flow", []),
                               ("ProcessorLeb128", ["ProcessorLeb128.exists_run", "ProcessorLeb128.result", "ProcessorLeb128.u32_result", "ProcessorLeb128.input_preserved"]),
                               ("ProcessorCoverage", coverage_claims),
                               *additions,
                               ("ProcessorSuite", [])]:
            checked = subprocess.run([*lean, "-o", work / f"{module}.olean", work / f"{module}.lean"],
                                     env=env, text=True, stdout=subprocess.PIPE)
            print(checked.stdout, end="", flush=True)
            checked.check_returncode()
            check_assumptions(claims, checked.stdout)
        check_claims(lean, env, extended)
        if args.replay:
            export = work / "processor.ndjson"
            with export.open("wb") as stream:
                subprocess.run([args.replay.resolve(), "ProcessorSuite", "--", *theorems],
                               env=env, stdout=stream, check=True)
            check_exported(export, theorems)
            subprocess.run(["con-leche", "--verified", "--jobs=2", export], check=True)


def check_claims(lean, env, extended):
    check_constant_claims(lean, env)
    check_leb128_claims(lean, env)
    check_copy_claims(lean, env)
    check_copy_select_claims(lean, env)
    check_clone_enter_claims(lean, env)
    check_clone_reserve_claims(lean, env)
    check_clone_resume_claims(lean, env)
    check_clone_zero_claims(lean, env)
    check_copy_return_claims(lean, env)
    check_copy_finish_claims(lean, env)
    if extended:
        check_immediate_claims(lean, env)
        check_vector_copy_claims(lean, env)
        check_large_copy_claims(lean, env)
        check_copy_loop_claims(lean, env)
        check_copy_wide_claims(lean, env)
        check_copy_wide_body_claims(lean, env)
        check_copy_body_claims(lean, env)
        check_clone_within_claims(lean, env)
        check_clone_wide_claims(lean, env)
        check_clone_capacity_claims(lean, env)
        check_clone_allocate_claims(lean, env)
    check_clone_images_claims(lean, env)
    check_clone_metadata_claims(lean, env)
    check_allocation_memory_claims(lean, env)
    check_slots_allocate_claims(lean, env)
    check_resize_wrapper_claims(lean, env)
    check_heap_claims(lean, env, extended)
    check_resize_claims(lean, env)
    check_slots_claims(lean, env)
    check_call_claims(lean, env)
    check_statement(lean, env, "ProcessorRunClaims", [
        ("(e.rip-base).toNat", "(e.addr-base).toNat"),
        ("< bs.length", "≤ bs.length"),
        ("< bs.length", "< bs.length+1"),
        (".seenBy o", ".seenBy []"),
        ("n u s = some", "n u out = some"),
        ("(_run :", "(_fixed : base = 0) (_run :"),
    ])
    check_statement(lean, env, "ProcessorClaims", [
        ("(_params :", "(_same : ts.length = xs.length) (_params :"),
        ("out.mem = s.mem", "True"),
        ("s.mem.word (s.reg 4) 8 0", "s.mem.word (s.reg 4) 4 0"),
        ("s.reg 4 + 8", "s.reg 4 + 16"),
        ("∀ e ∈ es, e.isStore = false", "True"),
        ("Observer.standard", "[]"),
        ("RuntimeArguments.accepts (ts.map BitVec.toNat)", "RuntimeArguments.accepts []"),
    ])
    check_statement(lean, env, "ProcessorArgumentsTraceClaims", [
        ('(_params :', '(_same : ts.length = xs.length) (_params :'),
        ('(_pc :', '(_fixed : base = 0) (_pc :'),
        ('out.mem = s.mem', 'True'),
        ('s.mem.word (s.reg 4) 8 0', 's.mem.word (s.reg 4) 4 0'),
        ('s.reg 4 + 8', 's.reg 4 + 16'),
        ('e.isStore = false', 'True'),
        ('Observer.standard', '[]'),
        ('RuntimeArguments.accepts (ts.map BitVec.toNat)', 'RuntimeArguments.accepts []'),
        ('bytesAt s.mem (s.reg 7) ts', 'bytesAt s.mem (s.reg 6) ts'),
        ('wordsAt s.mem (s.reg 2) xs', 'wordsAt s.mem (s.reg 3) xs'),
        ('s.reg 6 = BitVec.ofNat 64 ts.length', 's.reg 7 = BitVec.ofNat 64 ts.length'),
        ('s.reg 1 = BitVec.ofNat 64 xs.length', 's.reg 2 = BitVec.ofNat 64 xs.length'),
        ('e.addr = s.reg 4 ∧ e.size = 8', 'e.addr = s.reg 4+8 ∧ e.size = 8'),
        ('∧ e.size = 1)', '∧ e.size = 2)'),
        ('BitVec.ofNat 64 (8*j) ∧ e.size = 8', 'BitVec.ofNat 64 (8*j) ∧ e.size = 4'),
        ('∃ j < ts.length', '∃ j ≤ ts.length'),
        ('∃ j < xs.length', '∃ j ≤ xs.length'),
        ('BitVec.ofNat 64 (8*j)', 'BitVec.ofNat 64 (4*j)'),
        ('e.size = 0 ∨', 'True ∨'),
        ('[3,5,6,7,12,13,14,15]', '[3,5,6,7,12,13,14]'),
        ('(e.rip-base).toNat < 93', '(e.rip-base).toNat < 92'),
        ('(e.rip-base).toNat', '(e.addr-base).toNat'),
        ('ts.length < 2^64', 'ts.length ≤ 2^64'),
        ('xs.length < 2^64', 'xs.length ≤ 2^64'),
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
    check_statement(lean, env, "ProcessorRelocateTraceClaims", [
        ("(_valid :", "(_fixed : base = 0) (_valid :"),
        ("24 * rows.length", "16 * rows.length"),
        ("rows a.toNat", "rows.reverse a.toNat"),
        ("out.mem a = s.mem a", "True"),
        ("[2,4,5,8,9,10,11,12,13,14,15]", "[2,4,5,8,9,10,11,12,13,14]"),
        ("out.reg 6 = BitVec.ofNat 64 (base+Relocate.stop)", "out.reg 6 = BitVec.ofNat 64 Relocate.stop"),
        ("+ 55 ∧", "+ 50 ∧"),
        ("e.addr.toNat + e.size ≤ base+hi", "e.addr.toNat ≤ base+hi"),
        ("Observer.standard", "[]"),
        ("(_ordered : lo ≤ hi)", "(_ordered : lo < hi)"),
        ("(_fits : base+hi ≤ 2^64)", "(_fits : base+hi < 2^64)"),
        ("e.isStore = false →", "e.isStore = true →"),
        ("e.size = 0 ∨", "True ∨"),
        (".toNat+Relocate.first ≤ e.addr.toNat", ".toNat+Relocate.stop ≤ e.addr.toNat"),
        ("e.addr.toNat+e.size ≤", "e.addr.toNat ≤"),
        (".toNat+Relocate.stop)))", ".toNat+Relocate.stop+8)))"),
        ("(e.rip-", "(e.addr-"),
        (".toNat < 55", ".toNat < 54"),
    ])

    check_statement(lean, env, 'ProcessorResolutionTraceClaims', [
        ('(_pc :', '(_fixed : base = 0) (_pc :'),
        ('(_data :', '(_importsOnly : (s.reg 5).toNat < xs.length) (_data :'),
        ('out.rip = base+65', 'out.rip = base+64'),
        ('out.mem = s.mem', 'True'),
        ('((out.reg 7).toNat, (out.reg 1).toNat)', '((out.reg 1).toNat, (out.reg 7).toNat)'),
        ('(s.reg 13).toNat', '(s.reg 12).toNat'),
        ('(xs.map fun p => (p.1.toNat,p.2.toNat))', '(xs.map fun p => (p.2.toNat,p.1.toNat))'),
        ('(s.reg 5).toNat', '(s.reg 6).toNat'),
        ('[0,1,2,6,7,11,16,17,18,19]', '[0,1,2,4,6,7,11,16,17,18,19]'),
        ('Observer.standard', '[]'),
        ('e.isStore = false', 'True'),
        ('e.size = 0 ∨', 'True ∨'),
        ('e.size = 8 ∧', 'e.size = 4 ∧'),
        ('e.addr ∈', 'e.rip ∈'),
        ('s.reg 4+16,', 's.reg 4+24,'),
        ('s.reg 4+112,', 's.reg 4+104,'),
        ('position s+120', 'position s+128'),
        ('position s+136', 'position s+144'),
        ('(s.reg 5 <<< 1)*8+table s,', '(s.reg 5 <<< 1)*4+table s,'),
        ('(s.reg 5 <<< 1)*8+table s+8', '(s.reg 5 <<< 1)*8+table s+4'),
        ('(e.rip-base).toNat < 65', '(e.rip-base).toNat < 64'),
        ('(e.rip-base).toNat', '(e.addr-base).toNat'),
    ])
    check_statement(lean, env, "ProcessorResolutionClaims", [
        ("if (s.reg 5).toNat <", "if (s.reg 5).toNat ≤"),
        ("(s.reg 5 <<< 1)*8", "(s.reg 5 <<< 2)*8"),
        ("position s+120", "position s+128"),
        ("(s.mem.word slot 8 0, s.mem.word (slot+8) 8 0)", "(s.mem.word (slot+8) 8 0, s.mem.word slot 8 0)"),
        ("(s.reg 4+112)", "(s.reg 4+104)"),
        ("(s.reg 4+16)", "(s.reg 4+24)"),
        ("xs.length < 2^64", "xs.length ≤ 2^64"),
        ("BitVec.ofNat 64 xs.length", "BitVec.ofNat 64 (xs.length+1)"),
        ("(_pc :", "(_fixed : base = 0) (_pc :"),
        ("out.rip = base+65", "out.rip = base+64"),
        ("out.mem = s.mem", "True"),
        ("((out.reg 7).toNat, (out.reg 1).toNat)", "((out.reg 1).toNat, (out.reg 7).toNat)"),
        ("[0,1,2,6,7,11,16,17,18,19]", "[0,1,2,6,7,11,12,16,17,18,19]"),
        ("Observer.standard", "[]"),
        ("∀ e ∈ es, e.isStore = false", "True"),
        ("xs[i]? = some p", "xs[i+1]? = some p"),
        ("(16*i)) 8 0 = p.1", "(8*i)) 8 0 = p.1"),
    ])
    check_statement(lean, env, 'ProcessorGlobalTraceClaims', [
        ('(_pc :', '(_fixed : base = 0) (_pc :'),
        ('(_data :', '(_validRef : (s.reg 5).toNat < rs.length) (_data :'),
        ('base+71', 'base+70'),
        ('base+233', 'base+232'),
        ('out.mem = s.mem', 'True'),
        ('(out.reg 13).toNat', '(out.reg 12).toNat'),
        ('(s.reg 13).toNat', '(s.reg 12).toNat'),
        ('(rs.map fun g => (g.1.toNat,g.2))', '(rs.map fun g => (0,g.2))'),
        ('(vs.map BitVec.toNat)', '([] : List Nat)'),
        ('(s.reg 5).toNat', '(s.reg 6).toNat'),
        ('[0,1,2,5,6,7,11,13,16,17,18,19]', '[0,1,2,4,5,6,7,11,13,16,17,18,19]'),
        ('Observer.standard', '[]'),
        ('e.isStore = false', 'True'),
        ('e.size = 0 ∨', 'True ∨'),
        ('e.size = 8 ∧', 'e.size = 4 ∧'),
        ('e.addr ∈', 'e.rip ∈'),
        ('s.reg 4+16,', 's.reg 4+24,'),
        ('s.reg 4+112,', 's.reg 4+104,'),
        ('position s+144', 'position s+152'),
        ('position s+160', 'position s+168'),
        ('s.reg 3+32', 's.reg 3+24'),
        ('s.reg 3+48', 's.reg 3+40'),
        ('(s.reg 5 <<< 1)*8+refs s', '(s.reg 5 <<< 1)*4+refs s'),
        ('selected s*8+values s', 'selected s*4+values s'),
        ('(e.rip-base).toNat < 71', '(e.rip-base).toNat < 70'),
        ('(e.rip-base).toNat', '(e.addr-base).toNat'),
    ])
    check_statement(lean, env, "ProcessorGlobalClaims", [
        ('if (s.reg 5).toNat <', 'if (s.reg 5).toNat ≤'),
        ('if j.toNat <', 'if j.toNat ≤'),
        ('position s+160', 'position s+152'),
        ('position s+144', 'position s+136'),
        ('s.reg 3+48', 's.reg 3+40'),
        ('s.reg 3+32', 's.reg 3+24'),
        ('(s.reg 5 <<< 1)*8', '(s.reg 5 <<< 2)*8'),
        ('j*8+s.mem.word', 'j*16+s.mem.word'),
        ('(s.reg 4+112)', '(s.reg 4+104)'),
        ('(s.reg 4+16)', '(s.reg 4+24)'),
        ('rs.length < 2^64', 'rs.length ≤ 2^64'),
        ('vs.length < 2^64', 'vs.length ≤ 2^64'),
        ('BitVec.ofNat 64 rs.length →', 'BitVec.ofNat 64 (rs.length+1) →'),
        ('BitVec.ofNat 64 vs.length →', 'BitVec.ofNat 64 (vs.length+1) →'),
        ('(16*i)) 8 0 = g.1', '(8*i)) 8 0 = g.1'),
        ('(8*i)) 8 0 = x', '(16*i)) 8 0 = x'),
        ('vs[i]? = some x', 'vs[i+1]? = some x'),
        ('(_pc :', '(_fixed : base = 0) (_pc :'),
        ('base+71', 'base+70'),
        ('base+233', 'base+232'),
        ('(s.reg 13).toNat)', '(s.reg 0).toNat)'),
        ('(out.reg 13).toNat)', '(out.reg 12).toNat)'),
        ('(vs.map BitVec.toNat) (s.reg 5).toNat', '(vs.map BitVec.toNat) (s.reg 1).toNat'),
        ('out.mem = s.mem', 'True'),
        ('[0,1,2,5,6,7,11,13,16,17,18,19]', '[0,1,2,4,5,6,7,11,13,16,17,18,19]'),
        ('Observer.standard', '[]'),
        ('∀ e ∈ es, e.isStore = false', 'True'),
    ])
    check_statement(lean, env, "ProcessorExtendedCoverageClaims" if extended else "ProcessorCoverageClaims", [
        ("(93, 32, .complete)", "(92, 32, .complete)"),
        ("(93, 32, .complete)", "(93, 31, .complete)"),
        ("(93, 32, .complete)", "(93, 32, .decode)"),
        (("(175, 43, .decode)", "(175, 43, .complete)") if extended else
         ("(4, 1, .decode)", "(4, 1, .complete)")),
        *([("(825, 145, .complete)", "(824, 145, .complete)"),
           ("(825, 145, .complete)", "(825, 144, .complete)"),
           ("(825, 145, .complete)", "(825, 145, .decode)"),
           ("(518, 126, .complete)", "(517, 126, .complete)"),
           ("(518, 126, .complete)", "(518, 125, .complete)"),
           ("(363, 102, .complete)", "(363, 102, .decode)"),
           ("(232, 80, .complete)", "(231, 80, .complete)"),
           ("(232, 80, .complete)", "(232, 79, .complete)"),
           ("(232, 80, .complete)", "(232, 80, .decode)"),
           ("(486, 112, .complete)", "(485, 112, .complete)"),
           ("(486, 112, .complete)", "(486, 111, .complete)"),
           ("(486, 112, .complete)", "(486, 112, .decode)"),
           ("(278, 87, .complete)", "(277, 87, .complete)"),
           ("(278, 87, .complete)", "(278, 86, .complete)"),
           ("(278, 87, .complete)", "(278, 87, .decode)")] if extended else []),
    ])
    if extended:
        check_statement(lean, env, "ProcessorDivision32Claims", [
            ("bs[k]?", "bs[k+1]?"),
            ("(_pc :", "(_fixed : base = 0) (_pc :"),
            ("(_pc :", "(_nonzero : (s.reg 2).toNat % 2^32 ≠ 0) (_pc :"),
            ("(_pc :", "(_small : (s.reg 6).toNat < 2^32) (_pc :"),
            ("base.toNat + 232", "base.toNat + 231"),
            ("(_stackRoom : (s.reg 4).toNat + 8", "(_stackRoom : (s.reg 4).toNat + 7"),
            ("RuntimeDivision.divide 32", "RuntimeDivision.divide 64"),
            ("(2^31)", "(2^30)"),
            ("((s.reg 7).toNat % 256)", "((s.reg 7).toNat % 128)"),
            ("((s.reg 6).toNat % 2^32)", "((s.reg 7).toNat % 2^32)"),
            ("((s.reg 2).toNat % 2^32)", "((s.reg 1).toNat % 2^32)"),
            ("((s.reg 6).toNat % 2^32)", "((s.reg 6).toNat % 2^31)"),
            ("((s.reg 2).toNat % 2^32)", "((s.reg 2).toNat % 2^31)"),
            ("| none => out.reg 0 = 0", "| none => True"),
            ("| some v => out.reg 0 = 1", "| some v => out.reg 0 = 0"),
            ("(out.reg 2).toNat = v", "(out.reg 1).toNat = v"),
            ("s.mem.word (s.reg 4) 8 0", "s.mem.word (s.reg 4) 4 0"),
            ("out.reg 4 = s.reg 4+8", "out.reg 4 = s.reg 4+16"),
            ("out.mem = s.mem", "True"),
            ("[0,1,2,4,6,7,8,9,11,16,17,18,19]", "[0,1,2,3,4,6,7,8,9,11,16,17,18,19]"),
            ("Observer.standard", "[]"),
            ("e.isStore = false", "True"),
            ("(s.reg 4).toNat ≤ e.addr.toNat", "True"),
            ("e.addr.toNat+e.size ≤", "e.addr.toNat ≤"),
            ("(e.rip-base).toNat < 232", "(e.rip-base).toNat < 231"),
            ("(e.rip-base).toNat < 232", "True"),
        ])
        check_statement(lean, env, "ProcessorDivision64Claims", [
            ('bs[k]?', 'bs[k+1]?'),
            ('(_pc :', '(_fixed : base = 0) (_pc :'),
            ('(_pc :', '(_nonzero : (s.reg 2).toNat ≠ 0) (_pc :'),
            ('(_pc :', '(_small : (s.reg 6).toNat < 2^32) (_pc :'),
            ('base.toNat + 279', 'base.toNat + 278'),
            ('(_stackRoom : (s.reg 4).toNat + 8', '(_stackRoom : (s.reg 4).toNat + 7'),
            ('RuntimeDivision.divide 64', 'RuntimeDivision.divide 32'),
            ('(2^63)', '(2^62)'),
            ('((s.reg 7).toNat % 256)', '((s.reg 7).toNat % 128)'),
            ('(s.reg 6).toNat', '(s.reg 7).toNat'),
            ('(s.reg 2).toNat', '(s.reg 1).toNat'),
            ('(s.reg 6).toNat', '((s.reg 6).toNat % 2^32)'),
            ('(s.reg 2).toNat', '((s.reg 2).toNat % 2^32)'),
            ('| none => out.reg 0 = 0', '| none => True'),
            ('| some v => out.reg 0 = 1', '| some v => out.reg 0 = 0'),
            ('(out.reg 2).toNat = v', '(out.reg 1).toNat = v'),
            ('s.mem.word (s.reg 4) 8 0', 's.mem.word (s.reg 4) 4 0'),
            ('out.reg 4 = s.reg 4+8', 'out.reg 4 = s.reg 4+16'),
            ('out.mem = s.mem', 'True'),
            ('[0,1,2,4,7,8,9,11,16,17,18,19]', '[0,1,2,4,6,7,8,9,11,16,17,18,19]'),
            ('Observer.standard', '[]'),
            ('e.isStore = false', 'True'),
            ('(s.reg 4).toNat ≤ e.addr.toNat', 'True'),
            ('e.addr.toNat+e.size ≤', 'e.addr.toNat ≤'),
            ('(e.rip-base).toNat < 279', '(e.rip-base).toNat < 278'),
            ('(e.rip-base).toNat < 279', 'True'),
        ])
        check_statement(lean, env, "ProcessorComparisonClaims", [
            ('bs[k]?', 'bs[k+1]?'),
            ('(_pc :', '(_fixed : base = 0) (_pc :'),
            ('(_pc :', '(_validOp : 70 ≤ (s.reg 7).toNat % 256 ∧ (s.reg 7).toNat % 256 < 80) (_pc :'),
            ('(_pc :', '(_sign : (s.reg 1).toNat = 2^31) (_pc :'),
            ('(_pc :', '(_small : (s.reg 6).toNat < 2^32) (_pc :'),
            ('(_pc : s.rip = base)', '(_pc : s.rip = base+1)'),
            ('base.toNat + 296', 'base.toNat + 295'),
            ('(_stackRoom : (s.reg 4).toNat + 8', '(_stackRoom : (s.reg 4).toNat + 7'),
            ('((s.reg 7).toNat % 256)', '((s.reg 7).toNat % 128)'),
            ('(s.reg 6).toNat', '(s.reg 7).toNat'),
            ('(s.reg 2).toNat', '(s.reg 1).toNat'),
            ('(s.reg 1).toNat', '(s.reg 3).toNat'),
            ('(s.reg 6).toNat', '((s.reg 6).toNat % 2^32)'),
            ('(s.reg 2).toNat', '((s.reg 2).toNat % 2^32)'),
            ('(s.reg 1).toNat', '((s.reg 1).toNat % 2^32)'),
            ('(out.reg 0).toNat =', '(out.reg 2).toNat ='),
            ('(out.reg 0).toNat =', '0 ='),
            ('s.mem.word (s.reg 4) 8 0', 's.mem.word (s.reg 4) 4 0'),
            ('out.reg 4 = s.reg 4+8', 'out.reg 4 = s.reg 4+16'),
            ('out.mem = s.mem', 'True'),
            ('[0,1,4,6,8,9,16,17,18,19]', '[0,1,2,4,6,8,9,16,17,18,19]'),
            ('[0,1,4,6,8,9,16,17,18,19]', '[0,1,4,6,7,8,9,16,17,18,19]'),
            ('Observer.standard', '[]'),
            ('e.isStore = false', 'True'),
            ('(s.reg 4).toNat ≤ e.addr.toNat', 'True'),
            ('e.addr.toNat+e.size ≤', 'e.addr.toNat ≤'),
            ('(e.rip-base).toNat < 296', '(e.rip-base).toNat < 295'),
            ('(e.rip-base).toNat < 296', 'True'),
        ])
        check_statement(lean, env, "ProcessorUnaryClaims", [
            ("bs[k]?", "bs[k+1]?"),
            ("(_pc :", "(_fixed : base = 0) (_pc :"),
            ("(_pc :", "(_small : (s.reg 6).toNat < 2^32) (_pc :"),
            ("base.toNat + 278", "base.toNat + 277"),
            ("(_stackRoom : (s.reg 4).toNat + 8", "(_stackRoom : (s.reg 4).toNat + 7"),
            ("((s.reg 7).toNat % 256)", "((s.reg 7).toNat % 128)"),
            ("((s.reg 7).toNat % 256)", "((s.reg 6).toNat % 256)"),
            ("(s.reg 6).toNat with", "(s.reg 7).toNat with"),
            ("| none => out.reg 0 = 0", "| none => True"),
            ("| some v => out.reg 0 = 1", "| some v => out.reg 0 = 0"),
            ("(out.reg 2).toNat = v", "(out.reg 1).toNat = v"),
            ("s.mem.word (s.reg 4) 8 0", "s.mem.word (s.reg 4) 4 0"),
            ("out.reg 4 = s.reg 4+8", "out.reg 4 = s.reg 4+16"),
            ("out.mem = s.mem", "True"),
            ("[0,1,2,4,7,8,9,11,16,17,18,19]", "[0,1,2,4,6,7,8,9,11,16,17,18,19]"),
            ("Observer.standard", "[]"),
            ("e.isStore = false", "True"),
            ("(s.reg 4).toNat ≤ e.addr.toNat", "True"),
            ("e.addr.toNat+e.size ≤ (s.reg 4).toNat+8", "e.addr.toNat ≤ (s.reg 4).toNat+8"),
        ])
        check_statement(lean, env, "ProcessorByteClaims", [
            (".r 7 8, .imm 0x45", ".r 19 8, .imm 0x45"),
            (".r 16 8, .imm 0x80", ".r 4 8, .imm 0x80"),
            (".imm 0xff", ".imm (-1)"),
            (".r 15 8, .r 12 8", ".r 7 8, .r 4 8"),
            ("(p.2, p.1.length)", "(p.2, 1)"),
            ("decode bs = none", "decode bs = some (sI .nop [], bs.length)"),
            ("subFlags 8", "subFlags 32"),
            ("logicFlags 8", "logicFlags 64"),
            ("(.and (byteReg n) (byteReg m))", "(.or (byteReg n) (byteReg m))"),
        ])
        check_statement(lean, env, "ProcessorMovupsClaims", [
            ("[.v 15 128, .v 9 128]", "[.v 7 128, .v 1 128]"),
            ("[.v 1 128, .v 0 128]", "[.v 0 128, .v 1 128]"),
            ("disp := -16", "disp := 240"),
            ("index := some (12,4), disp := 1", "index := some (4,4), disp := 1"),
            ("rel := true, disp := -4", "rel := false, disp := -4"),
            ("(p.2, p.1.length)", "(p.2, 3)"),
            ("decode bs = none", "decode bs = some (sI .nop [], bs.length)"),
            ("size := 16, align := 1, load := true", "size := 8, align := 1, load := true"),
            ("size := 16, align := 1, load := false", "size := 16, align := 16, load := false"),
            ("(Loc.v d 1, .m 1)", "(Loc.v d 1, .m 0)"),
            ("store := [.reg (Loc.v a 0), .reg (Loc.v a 1)]", "store := [.reg (Loc.v a 1), .reg (Loc.v a 0)]"),
            ("(Loc.v d 1, .reg (Loc.v a 1))]", "(Loc.v d 1, .reg (Loc.v a 1)), (Loc.v d 2, .c 0)]"),
        ])
        check_statement(lean, env, "ProcessorVmovupsClaims", [
            ("[.v 15 128, .v 9 128]", "[.v 7 128, .v 1 128]"),
            ("[.v 9 256, .v 15 256]", "[.v 15 256, .v 9 256]"),
            ("[.v 0 128, .v 0 128]", "[.v 0 128, .v 1 128]"),
            ("[0xc5,0xfc,0x10,0x07]", "[0xc5,0xf8,0x10,0x07]"),
            ("[0xc4,0xe1,0xf8,0x10,0xc1]", "[0xc4,0xe1,0xfc,0x10,0xc1]"),
            ("[0xc5,0xf0,0x10,0xc1]", "[0xc5,0xf8,0x10,0xc1]"),
            ("vI .vmovupd", "vI .vmovups"),
            ("disp := -16", "disp := 240"),
            ("index := some (12,4), disp := 1", "index := some (4,4), disp := 1"),
            ("rel := true, disp := -4", "rel := false, disp := -4"),
            ("(p.2, p.1.length)", "(p.2, 4)"),
            ("size := if wide then 32 else 16, align := 1, load := true",
             "size := 16, align := 1, load := true"),
            ("size := if wide then 32 else 16, align := 1, load := false",
             "size := if wide then 32 else 16, align := 16, load := false"),
            ("(Loc.v d 3, if wide then .m 3 else .c 0)", "(Loc.v d 3, .m 3)"),
            ("store := [.reg (Loc.v a 0), .reg (Loc.v a 1)]", "store := [.reg (Loc.v a 1), .reg (Loc.v a 0)]"),
            ("(Loc.v d 2, if wide then .reg (Loc.v a 2) else .c 0)",
             "(Loc.v d 2, if wide then .reg (Loc.v a 2) else .reg (Loc.v d 2))"),
        ])
        check_statement(lean, env, "ProcessorVandpsClaims", [
            ("[.v 0 256, .v 4 256, .v 3 256]", "[.v 0 256, .v 5 256, .v 3 256]"),
            ("[.v 15 128, .v 9 128, .v 9 128]", "[.v 7 128, .v 9 128, .v 1 128]"),
            ("[.v 0 128, .v 0 128, .v 0 128]", "[.v 0 128, .v 0 128, .v 1 128]"),
            ("[0xc5,0xdc,0x54,0xc3]", "[0xc5,0xd8,0x54,0xc3]"),
            ("[0xc4,0xe1,0xf8,0x54,0xc1]", "[0xc4,0xe1,0xf9,0x54,0xc1]"),
            ("[0xf0,0xc5,0xf8,0x54,0xc1]", "[0xc5,0xf8,0x54,0xc1]"),
            ("disp := -16", "disp := 240"),
            ("rel := true", "rel := false"),
            ("(p.2, p.1.length)", "(p.2, 4)"),
            ("size := if wide then 32 else 16", "size := 16"),
            ("align := 1", "align := 16"),
            ("load := true", "load := false"),
            ("(Loc.v d 0, .and (.reg (Loc.v a 0)) (.reg (Loc.v b 0)))",
             "(Loc.v d 0, .or (.reg (Loc.v a 0)) (.reg (Loc.v b 0)))"),
            ("(Loc.v d 3, if wide then .and (.reg (Loc.v a 3)) (.m 3) else .c 0)",
             "(Loc.v d 3, if wide then .and (.reg (Loc.v a 3)) (.m 3) else .reg (Loc.v d 3))"),
            ("(Loc.v d 1, .and (.reg (Loc.v a 1)) (.m 1))",
             "(Loc.v d 1, .and (.reg (Loc.v a 1)) (.m 0))"),
        ])
        check_statement(lean, env, "ProcessorDiv32Claims", [
            ("sI .div [.r 9 32]", "sI .div [.r 1 32]"),
            ("sI .div [.r 2 32]", "sI .div [.r 1 32]"),
            ("sI .div [.r 1 32]", "sI .div [.r 1 64]"),
            ("sI .not [.r 1 32]", "sI .div [.r 1 32]"),
            ("[0xf7,0x31]", "[0xf7,0xf1]"),
            ("[0x66,0xf7,0xf1]", "[0xf7,0xf1]"),
            ("(p.2, p.1.length)", "(p.2, 1)"),
            ("(rax, .op .div2", "(rax, .op .rem2"),
            ("sets := [(rax,", "sets := [(rdx,"),
            ("(rdx, .op .rem2", "(rax, .op .rem2"),
            ("undef := [.cf, .zf, .sf, .of]", "undef := []"),
            ("leaks := [(E.reg rdx).ext 0 32, (E.reg rax).ext 0 32, (E.reg c).ext 0 32]", "leaks := []"),
            ("require := [.op2 .ltu", "require := [.op2 .eqz"),
            ("require := [.op2 .ltu ((E.reg rdx).ext 0 32) ((E.reg c).ext 0 32)]",
             "require := [.op2 .ltu ((E.reg rdx).ext 0 32) ((E.reg c).ext 0 64)]"),
            ("d.toNat < c.toNat", "d.toNat ≤ c.toNat"),
            ("< 2 ^ 32", "< 2 ^ 64"),
            ("c.toNat ≠ 0", "True"),
            ("d.toNat < c.toNat ↔", "a.toNat < c.toNat ↔"),
        ])
        check_statement(lean, env, "ProcessorTzcntClaims", [
            ("sI .tzcnt [.r 15 64, .r 9 64]", "sI .tzcnt [.r 7 64, .r 9 64]"),
            ("sI .tzcnt [.r 0 64, .r 8 64]", "sI .tzcnt [.r 0 64, .r 0 64]"),
            ("index := some (12,4), disp := -16", "index := some (4,4), disp := -16"),
            ("rel := true, disp := -4", "rel := true, disp := 4"),
            ("(p.2, p.1.length)", "(p.2, 1)"),
            ("[0xf3,0x0f,0xbc,0xc1]", "[0xf3,0x48,0x0f,0xbc,0xc1]"),
            ("[0x48,0x0f,0xbc,0xc1]", "[0xf3,0x48,0x0f,0xbc,0xc1]"),
            ("[(d, .op1 .tzcnt (.reg a))", "[(d, .op1 .lzcnt (.reg a))"),
            ("[(d, .op1 .tzcnt (.reg a))", "[(a, .op1 .tzcnt (.reg a))"),
            ("(Loc.cf, .op1 .eqz (.reg a))", "(Loc.cf, .op1 .eqz (.reg d))"),
            ("(Loc.zf, .op1 .eqz (.op1 .tzcnt (.reg a)))", "(Loc.zf, .op1 .eqz (.reg a))"),
            ("undef := [.sf, .of] } : Micro) :=\n  @register_effect", "undef := [] } : Micro) :=\n  @register_effect"),
            ("m.size = 8 →", "m.size = 16 →"),
            ("size := 8, load := true", "size := 16, load := true"),
            ("size := 8, load := true", "size := 8, align := 8, load := true"),
            ("[(d, .op1 .tzcnt (.m 0))", "[(d, .op1 .tzcnt (.m 1))"),
            ("undef := [.sf, .of] } : Micro) :=\n  @memory_effect", "undef := [] } : Micro) :=\n  @memory_effect"),
        ])
        check_statement(lean, env, "ProcessorMovmskpdClaims", [
            ("vI .vmovmskpd [.r 0 32, .v 15 256]", "vI .vmovmskpd [.r 0 32, .v 7 256]"),
            ("vI .vmovmskpd [.r 15 32, .v 9 256]", "vI .vmovmskpd [.r 7 32, .v 9 256]"),
            ("vI .vmovmskpd [.r 8 32, .v 3 128]", "vI .vmovmskpd [.r 8 64, .v 3 128]"),
            ("vI .vmovmskps [.r 0 32, .v 1 256]", "vI .vmovmskpd [.r 0 32, .v 1 256]"),
            ("(p.2, p.1.length)", "(p.2, 1)"),
            ("[0xc5,0xe9,0x50,0xc1]", "[0xc5,0xf9,0x50,0xc1]"),
            ("sets := [(d, if wide then", "sets := [(a, if wide then"),
            ("(Loc.v a 2)).ext 63 1", "(Loc.v a 2)).ext 31 1"),
            ("(Loc.v a 3)).ext 63 1", "(Loc.v a 2)).ext 63 1"),
            (".shl 2)", ".shl 1)"),
            (".shl 3)", ".shl 4)"),
        ])
        check_statement(lean, env, "ProcessorLzcntClaims", [
            ("sI .lzcnt [.r 8 32, .r 1 32]", "sI .lzcnt [.r 0 32, .r 1 32]"),
            ("sI .lzcnt [.r 7 64, .r 6 64]", "sI .lzcnt [.r 7 32, .r 6 32]"),
            ("sI .lzcnt [.r 0 32, .r 8 32]", "sI .lzcnt [.r 0 32, .r 0 32]"),
            ("size := 4, base := some 13, index := some (12,4), disp := -16",
             "size := 4, base := some 13, index := some (4,4), disp := -16"),
            ("size := 8, rel := true, disp := -4", "size := 8, rel := true, disp := 4"),
            ("(p.2, p.1.length)", "(p.2, 1)"),
            ("[0x0f,0xbd,0xc1]", "[0xf3,0x0f,0xbd,0xc1]"),
            ("[0x48,0x0f,0xbd,0xc1]", "[0xf3,0x48,0x0f,0xbd,0xc1]"),
            ("let src := if wide then E.reg a else (E.reg a).ext 0 32",
             "let src := E.reg a"),
            (".sub (.op1 .lzcnt src) (.nat 32)", ".sub (.op1 .lzcnt src) (.nat 31)"),
            ("({ sets := [(d, if wide then count else count.ext 0 32)", "({ sets := [(d, count)"),
            ("({ sets := [(d, if wide then count else count.ext 0 32)",
             "({ sets := [(a, if wide then count else count.ext 0 32)"),
            ("(Loc.cf, .op1 .eqz src)", "(Loc.cf, .op1 .eqz count)"),
            ("(Loc.cf, .op1 .eqz src), (Loc.zf, .op1 .eqz count)",
             "(Loc.cf, .op1 .eqz src), (Loc.zf, .op1 .eqz src)"),
            ("undef := [.sf, .of] } : Micro) :=\n  @register_effect",
             "undef := [] } : Micro) :=\n  @register_effect"),
            ("m.size = (if wide then 8 else 4) →", "m.size = 8 →"),
            ("size := if wide then 8 else 4, load := true", "size := 8, load := true"),
            ("size := if wide then 8 else 4, load := true",
             "size := if wide then 8 else 4, align := 4, load := true"),
            ("(Loc.cf, .op1 .eqz (.m 0))", "(Loc.cf, .op1 .eqz (.m 1))"),
            ("undef := [.sf, .of] } : Micro) :=\n  @memory_effect",
             "undef := [] } : Micro) :=\n  @memory_effect"),
        ])


def check_slots_resume_claims(lean, env):
    check_statement(lean, env, 'ProcessorSlotsResumeClaims', [
        ('(_pc :', '(_fixed : base = 0) (_pc :'),
        ('(_loaded : (ProcessorRun.image bs).In base s.mem)', '(_loaded : True)'),
        ('s.rip = base+126)', 's.rip = base+125)'),
        ('(∀ j < 8, 8 ≤ (s.reg 4+16', '(∀ j < 7, 8 ≤ (s.reg 4+16'),
        ('[descriptor s,descriptor s+8], ∀ j < 8,', '[descriptor s], ∀ j < 8,'),
        ('[descriptor s,descriptor s+8,descriptor s+16], ∀ j < 8,', '[descriptor s,descriptor s+8], ∀ j < 8,'),
        ('s.reg 4+40+BitVec.ofNat 64 j-a', 's.reg 4+40+BitVec.ofNat 64 j+a'),
        ('∀ k < 177,', '∀ k < 176,'),
        ('let d := s.mem.word (s.reg 4+32) 8 0', 'let d := s.mem.word (s.reg 4+32) 4 0'),
        ('let n := s.mem.word (s.reg 4+24)', 'let n := s.mem.word (s.reg 4+16)'),
        ('let cap := s.mem.word (s.reg 4+16)', 'let cap := s.mem.word (s.reg 4+24)'),
        ('let old := s.mem.word (d+16)', 'let old := s.mem.word (d+8)'),
        ('s.mem.write d 8 [s.reg 0]', 's.mem.write d 8 [s.reg 1]'),
        ('.write (d+8) 8 [cap]', '.write (d+8) 4 [cap]'),
        ('(0,cap)', '(0,n)'),
        ('(2,d)', '(2,cap)'),
        ('(4,s.reg 4+48)', '(4,s.reg 4+40)'),
        ('(6,n)', '(6,cap)'),
        ('(7,d)', '(7,n)'),
        ('(.carry 64)', '(.carry 32)'),
        ('(.ovfAdd 64)', '(.ovfSub 64)'),
        ('(17,W.ofBool (old+n = 0))', '(17,0)'),
        ('63 1)', '31 1)'),
        ('mem := m.write (d+16) 8 [old+n]', 'mem := m.write (d+16) 8 [old-n]'),
        ('rip := s.mem.word (s.reg 4+40) 8 0', 'rip := s.mem.word (s.reg 4+40) 4 0'),
        ('Observer.standard', '[]'),
        ('∀ e ∈ es,', '∀ e ∈ ([] : List Event),'),
        ('e.size = 0 ∧ e.isStore = false', 'e.size = 0 ∧ True'),
        ('e.size = 8 ∧', 'e.size = 4 ∧'),
        ('then [d,d+8,d+16]', 'then [d,d+8]'),
        ('s.reg 4+24,d+16,s.reg 4+40]', 's.reg 4+24,d+16]'),
        ('[126,131,136,139,144,148,153,156,19,23]', '[126,131,136,139,144,148,153,156,19,175]'),
    ])
    check_statement(lean, env, 'ProcessorSlotsResumeGrowthClaims', [
        ('(_room :', '(_extra : requested s = 0) (_room :'),
        ('8 0).toNat ≤ (s.mem.word (s.reg 4+16)', '8 0).toNat < (s.mem.word (s.reg 4+16)'),
        ('      (s.mem.word (s.reg 4+24) 8 0).toNat ≤\n        (s.mem.word', '      (s.mem.word (s.reg 4+24) 8 0).toNat <\n        (s.mem.word'),
        ('((resumeOutput s).mem.word', '(s.mem.word'),
        ('((resumeOutput s).mem.word (descriptor s+16)', '((resumeOutput s).mem.word (descriptor s+8)'),
        ('((resumeOutput s).mem.word (descriptor s+16) 8 0)', '((resumeOutput s).mem.word (descriptor s+16) 4 0)'),
        ('8 0).toNat =\n      (s.mem.word', '8 0).toNat =\n      1+(s.mem.word'),
        ('(s.mem.word (s.reg 4+24) 8 0).toNat ∧', '(s.mem.word (s.reg 4+16) 8 0).toNat ∧'),
        ('(s.mem.word (s.reg 4+16) 8 0).toNat :=', '(s.mem.word (s.reg 4+24) 8 0).toNat :='),
    ])


def check_slots_enter_claims(lean, env):
    common = [
        ('(_pc :', '(_fixed : base = 0) (_pc :'),
        ('(_loaded : (ProcessorRun.image bs).In base s.mem)', '(_loaded : True)'),
        ('s.rip = base)', 's.rip = base+1)'),
        ('(_stack : 48 ≤', '(_stack : 40 ≤'),
        ('< 2^63 ∧', '< 2^64 ∧'),
        ('(s.reg 15).toNat ≤ (s.reg 4).toNat-40', '(s.reg 14).toNat ≤ (s.reg 4).toNat-40'),
        ('[s.reg 4-16,s.reg 4-8,s.reg 4-24], ∀ j < 8,', '[s.reg 4-16,s.reg 4-8], ∀ j < 8,'),
        ('∀ j < 8,', '∀ j < 7,'),
        ('∀ k < 177,', '∀ k < 176,'),
        ('base+BitVec.ofNat 64 k-a', 'base+BitVec.ofNat 64 k+a'),
        ('s.mem.write (s.reg 4-16) 8 [s.reg 6]', 's.mem.write (s.reg 4-16) 8 [s.reg 7]'),
        ('.write (s.reg 4-8) 8 [s.reg 7]', '.write (s.reg 4-8) 4 [s.reg 7]'),
        ('let m := m.write (s.reg 4-24) 8 [cap]', 'let m := m.write (s.reg 4-32) 8 [cap]'),
        ('(0,4)', '(0,8)'),
        ('(1,cap)', '(1,s.reg 6)'),
        ('(4,s.reg 4-48)', '(4,s.reg 4-40)'),
        ('(6,s.mem.word (s.reg 7) 8 0)', '(6,s.mem.word (s.reg 7) 4 0)'),
        ('(7,s.reg 4-40)', '(7,s.reg 4-48)'),
        ('(8,8)', '(8,4)'),
        ('(9,8)', '(9,4)'),
        ('(.borrow 64)', '(.borrow 32)'),
        ('(.ovfSub 64)', '(.ovfAdd 64)'),
        ('(17,W.ofBool (s.reg 4-40-s.reg 15 = 0))', '(17,0)'),
        ('63 1)', '31 1)'),
        ('mem := m.write (s.reg 4-48) 8 [base+126]', 'mem := m.write (s.reg 4-48) 8 [base+121]'),
        ('rip := base+(-21808)', 'rip := base+(-21800)'),
        ('Observer.standard', '[]'),
        ('∀ e ∈ es,', '∀ e ∈ ([] : List Event),'),
        ('e.size = 0 ∧ e.isStore = false', 'e.size = 0 ∧ True'),
        ('e.size = 8 ∧', 'e.size = 4 ∧'),
        ('then [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48]', 'then [s.reg 4-16,s.reg 4-8,s.reg 4-24]'),
        ('else [s.reg 7+16,s.reg 7+8,s.reg 7]', 'else [s.reg 7+16,s.reg 7+8]'),
        ('(e.rip-base).toNat < 126', '(e.rip-base).toNat < 177'),
    ]
    check_statement(lean, env, 'ProcessorSlotsEnterClaims', common + [
        ('s.mem.word (s.reg 7+16) 8 0 = 0', 's.mem.word (s.reg 7+16) 8 0 = 1'),
        ('s.mem.word (s.reg 7+8) 8 0 = 0', 's.mem.word (s.reg 7+8) 8 0 = 1'),
        ('(_nonzero : s.reg 6 ≠ 0)', '(_nonzero : s.reg 5 ≠ 0)'),
        ('if (s.reg 6).toNat < 4 then 4 else s.reg 6', 'if (s.reg 6).toNat < 4 then 8 else s.reg 6'),
        ('(2,0)', '(2,cap)'),
    ])
    check_statement(lean, env, 'ProcessorSlotsEnterGrowthClaims', common + [
        ('(_growth :', '(_extra : s.reg 6 = 1) (_growth :'),
        ('8 0).toNat ≤ (s.mem.word', '8 0).toNat < (s.mem.word'),
        ('8 0).toNat < (s.reg 6).toNat ∧', '8 0).toNat ≤ (s.reg 6).toNat ∧'),
        ('8 0).toNat+(s.reg 6).toNat < 2^64)', '8 0).toNat+(s.reg 6).toNat ≤ 2^64)'),
        ('let cap : W := growthWanted s', 'let cap : W := wanted s'),
        ('(2,s.mem.word (s.reg 7+8) 8 0)', '(2,0)'),
    ])
    check_statement(lean, env, 'ProcessorSlotsCapacityClaims', [
        ('∀ (s : State),', '∀ (s : State) (_extra : s.reg 6 = 0),'),
        ('(if (s.reg 6).toNat < 4 then (4 : W) else s.reg 6).toNat =', '(if (s.reg 6).toNat < 4 then (8 : W) else s.reg 6).toNat ='),
        ('max 4 (s.reg 6).toNat', 'max 8 (s.reg 6).toNat'),
        ('(s.reg 6).toNat ≤ (if', '(s.reg 6).toNat < (if'),
        ('      4 ≤ (if', '      8 ≤ (if'),
        ('else s.reg 6).toNat :=', 'else s.reg 5).toNat :='),
    ])
    check_statement(lean, env, 'ProcessorSlotsGrowthCapacityClaims', [
        ('∀ (s : State)', '∀ (s : State) (_zero : s.reg 6 = 0)'),
        ('(s.reg 6).toNat < 2^64)', '(s.reg 6).toNat ≤ 2^64)'),
        ('(growthWanted s).toNat', '(wanted s).toNat'),
        ('max 4', 'max 8'),
        ('max ((s.mem.word (s.reg 7+16) 8 0).toNat+(s.reg 6).toNat)', 'max ((s.mem.word (s.reg 7+16) 8 0).toNat)'),
        ('min (2^64-1)', 'min (2^64-2)'),
        ('(2*(s.mem.word', '(3*(s.mem.word'),
        ('(s.reg 7+8) 8 0).toNat)))', '(s.reg 7+16) 8 0).toNat)))'),
    ])


def copy_statement_mutations():
    """Protect the scalar block's exact effects, byte specification and footprint."""
    return [
        ('∀ (_lo :', '∀ (_fixed : base = 0) (_lo :'),
        ('(_lo : 8 ≤', '(_lo : 7 ≤'),
        ('(_hi : (s.reg 0).toNat ≤ 16)', '(_hi : (s.reg 0).toNat ≤ 17)'),
        ('(_loaded : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)', '(_loaded : True)'),
        ('(_pc : s.rip = base+157)', '(_pc : s.rip = base+156)'),
        ('let q := s.reg 0+(-8)', 'let q := s.reg 0+(-7)'),
        ('[(0,q),(7,', '[(0,q),(6,'),
        ('(2,s.mem.word (q+s.reg 3) 8 0)', '(2,s.mem.word (q+s.reg 3) 4 0)'),
        ('(16,Op.eval (.carry 64)', '(16,Op.eval (.carry 32)'),
        ('(.ovfAdd 64)', '(.ovfSub 64)'),
        ('(17,W.ofBool (q=0))', '(17,W.ofBool (q=1))'),
        ('(18,W.ext q 63 1)', '(18,W.ext q 31 1)'),
        ('mem := (s.mem.write (s.reg 1) 8', 'mem := (s.mem.write (s.reg 1) 4'),
        ('.write (q+s.reg 1) 8 [s.mem.word (q+s.reg 3) 8 0]', '.write (q+s.reg 1) 8 [s.mem.word (s.reg 3) 8 0]'),
        ('rip := base+300', 'rip := base+299'),
        ('e.size = 0 ∧ e.isStore = false', 'e.size = 0 ∧ True'),
        ('(e.size = 8 ∧', '(e.size = 4 ∧'),
        ('then [s.reg 1,q+s.reg 1]', 'then [s.reg 1]'),
        ('else [s.reg 3,q+s.reg 3]', 'else [s.reg 3]'),
        ('Observer.standard', '[]'),
        ('if (a-s.reg 1).toNat < (s.reg 0).toNat then', 'if (a-s.reg 1).toNat ≤ (s.reg 0).toNat then'),
        ('s.mem (s.reg 3+(a-s.reg 1)) else s.mem a', 's.mem (s.reg 3+(a-s.reg 1)) else 0'),
        ('s.mem (s.reg 3+(a-s.reg 1)) else s.mem a', 's.mem (s.reg 3+(a-s.reg 1)+1) else s.mem a'),
    ]


def copy_code_mutations():
    return [
        ('(_code : ∀ a ∈ [s.reg 1,q+s.reg 1],', '(_code : ∀ a ∈ [s.reg 1],'),
        ('∀ i < 518, 8 ≤', '∀ i < 517, 8 ≤'),
        ('∀ i < 518, 8 ≤', '∀ i < 518, 7 ≤'),
    ]


def check_copy_claims(lean, env):
    check_statement(lean, env, "ProcessorCopyClaims", copy_statement_mutations() + copy_code_mutations() + [
        ('some (expected,es)', 'some (s,es)'),
        ('∀ e ∈ es, footprint e', '∀ e ∈ es, True'),
        ('∧ (e.rip-base).toNat < 518', '∧ (e.rip-base).toNat < 517'),
    ])
    check_statement(lean, env, "ProcessorCopyMemoryClaims", [
        ('(_lo : 8 ≤', '(_lo : 7 ≤'),
        ('(_hi : (s.reg 0).toNat ≤ 16)', '(_hi : (s.reg 0).toNat ≤ 17)'),
        ('(s.mem.write (s.reg 1) 8', '(s.mem.write (s.reg 1) 4'),
        ('[s.mem.word (s.reg 3) 8 0]', '[s.mem.word (s.reg 3) 4 0]'),
        ('.write (s.reg 0+(-8)+s.reg 1) 8', '.write (s.reg 0+(-7)+s.reg 1) 8'),
        ('[s.mem.word (s.reg 0+(-8)+s.reg 3) 8 0]', '[s.mem.word (s.reg 0+(-7)+s.reg 3) 8 0]'),
        ('if (a-s.reg 1).toNat < (s.reg 0).toNat then', 'if (a-s.reg 1).toNat ≤ (s.reg 0).toNat then'),
        ('s.mem (s.reg 3+(a-s.reg 1)) else s.mem a', 's.mem (s.reg 3+(a-s.reg 1)) else 0'),
    ])


def vector_copy_statement_mutations():
    """Protect both VEX widths, all vector lanes and the exact copied interval."""
    return [
        ('∀ (_lo :', '∀ (_fixed : base = 0) (_lo :'),
        ('let w : Nat := if wide then 32 else 16', 'let w : Nat := if wide then 16 else 32'),
        ('let q := s.reg 0+(-(BitVec.ofNat 64 w))', 'let q := s.reg 0+(-(BitVec.ofNat 64 (w+1)))'),
        ('(_lo : w ≤', '(_lo : w-1 ≤'),
        ('(_hi : (s.reg 0).toNat ≤ 2*w)', '(_hi : (s.reg 0).toNat ≤ 3*w)'),
        ('(_image : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)', '(_image : True)'),
        ('if wide then 491 else 464', 'if wide then 490 else 464'),
        ('if wide then 491 else 464', 'if wide then 491 else 463'),
        ('[(0,q),(16,', '[(0,q+1),(16,'),
        ('(.carry 64)', '(.carry 32)'),
        ('(.ovfAdd 64)', '(.ovfSub 64)'),
        ('(17,W.ofBool (q=0))', '(17,W.ofBool (q=1))'),
        ('(18,W.ext q 63 1)', '(18,W.ext q 31 1)'),
        ('mem := (s.mem.write (s.reg 1) w first)', 'mem := (s.mem.write (s.reg 1) w last)'),
        ('.write (q+s.reg 1) w last', '.write (q+s.reg 1) w first'),
        ('.write (q+s.reg 1) w last', '.write (q+s.reg 1) (w-1) last'),
        ('rip := base+300', 'rip := base+299'),
        ('e.size = 0 ∧ e.isStore = false', 'e.size = 0 ∧ True'),
        ('(e.size = w ∧', '(e.size = w-1 ∧'),
        ('then [s.reg 1,q+s.reg 1]', 'then [s.reg 1]'),
        ('else [s.reg 3,q+s.reg 3]', 'else [s.reg 3]'),
        ('Observer.standard', '[]'),
        ('if (a-s.reg 1).toNat < (s.reg 0).toNat then', 'if (a-s.reg 1).toNat ≤ (s.reg 0).toNat then'),
        ('s.mem (s.reg 3+(a-s.reg 1)) else s.mem a', 's.mem (s.reg 3+(a-s.reg 1)) else 0'),
        ('s.mem (s.reg 3+(a-s.reg 1)) else s.mem a', 's.mem (s.reg 3+(a-s.reg 1)+1) else s.mem a'),
        ('(Loc.v 1 0,s.mem.word (s.reg 3) w 0)', '(Loc.v 1 0,s.mem.word (s.reg 3) w 1)'),
        ('(Loc.v 1 1,s.mem.word (s.reg 3) w 1)', '(Loc.v 1 1,s.mem.word (s.reg 3) w 2)'),
        ('(Loc.v 1 2,if wide then s.mem.word (s.reg 3) w 2 else 0)', '(Loc.v 1 2,if wide then s.mem.word (s.reg 3) w 2 else 1)'),
        ('(Loc.v 1 3,if wide then s.mem.word (s.reg 3) w 3 else 0)', '(Loc.v 1 3,if wide then s.mem.word (s.reg 3) w 3 else 1)'),
        ('(Loc.v 1 4,0)', '(Loc.v 1 4,1)'),
        ('(Loc.v 1 5,0)', '(Loc.v 1 5,1)'),
        ('(Loc.v 1 6,0)', '(Loc.v 1 6,1)'),
        ('(Loc.v 1 7,0)', '(Loc.v 1 7,1)'),
        ('(Loc.v 0 0,s.mem.word (q+s.reg 3) w 0)', '(Loc.v 0 0,s.mem.word (q+s.reg 3) w 1)'),
        ('(Loc.v 0 1,s.mem.word (q+s.reg 3) w 1)', '(Loc.v 0 1,s.mem.word (q+s.reg 3) w 2)'),
        ('(Loc.v 0 2,if wide then s.mem.word (q+s.reg 3) w 2 else 0)', '(Loc.v 0 2,if wide then s.mem.word (q+s.reg 3) w 2 else 1)'),
        ('(Loc.v 0 3,if wide then s.mem.word (q+s.reg 3) w 3 else 0)', '(Loc.v 0 3,if wide then s.mem.word (q+s.reg 3) w 3 else 1)'),
        ('(Loc.v 0 4,0)', '(Loc.v 0 4,1)'),
        ('(Loc.v 0 5,0)', '(Loc.v 0 5,1)'),
        ('(Loc.v 0 6,0)', '(Loc.v 0 6,1)'),
        ('(Loc.v 0 7,0)', '(Loc.v 0 7,1)'),
    ]


def vector_copy_code_mutations():
    return [
        ('(_code : ∀ a ∈ [s.reg 1,q+s.reg 1],', '(_code : ∀ a ∈ [s.reg 1],'),
        ('∀ i < 518, w ≤', '∀ i < 517, w ≤'),
        ('∀ i < 518, w ≤', '∀ i < 518, w-1 ≤'),
    ]


def check_vector_copy_claims(lean, env):
    check_statement(lean, env, "ProcessorCopyVectorClaims", vector_copy_statement_mutations() + vector_copy_code_mutations() + [
        ('some (expected,es)', 'some (s,es)'),
        ('∀ e ∈ es, footprint e', '∀ e ∈ es, True'),
        ('∧ (e.rip-base).toNat < 518', '∧ (e.rip-base).toNat < 517'),
    ])


def large_copy_statement_mutations():
    return [('∀ (_lo :', '∀ (_fixed : base = 0) (_lo :'),
     ('let q := s.reg 0+(-64)', 'let q := s.reg 0+(-63)'),
     ('(_lo : 64 ≤', '(_lo : 63 ≤'),
     ('(_hi : (s.reg 0).toNat ≤ 128)', '(_hi : (s.reg 0).toNat ≤ 129)'),
     ('(_image : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)', '(_image : True)'),
     ('(_pc : s.rip = base+361)', '(_pc : s.rip = base+360)'),
     ('let initial := setAll s.reg [(2,q)]', 'let initial := setAll s.reg [(2,q+1)]'),
     ('(.borrow 64)', '(.borrow 32)'),
     ('(.ovfSub 64)', '(.ovfAdd 64)'),
     ('(17,W.ofBool (s.reg 0-128=0))', '(17,W.ofBool (s.reg 0-127=0))'),
     ('(18,W.ext (s.reg 0-128) 63 1)', '(18,W.ext (s.reg 0-128) 31 1)'),
     ('(s.mem.write (s.reg 1) 32 words0)', '(s.mem.write (s.reg 1) 16 words0)'),
     ('.write (s.reg 1+32) 32 words1', '.write (s.reg 1+31) 32 words1'),
     ('(q+s.reg 1) 32 words2', '(q+s.reg 1) 32 words1'),
     ('.write (q+(s.reg 1+32)) 32 words3', '.write (q+(s.reg 1+32)) 32 words0'),
     ('rip := base+300', 'rip := base+299'),
     ('e.size = 0 ∧ e.isStore = false', 'e.size = 0 ∧ True'),
     ('(e.size = 32 ∧', '(e.size = 16 ∧'),
     ('then [s.reg 1,s.reg 1+32,q+s.reg 1,q+(s.reg 1+32)]', 'then [s.reg 1,s.reg 1+32,q+s.reg 1]'),
     ('else [s.reg 3,s.reg 3+32,q+s.reg 3,q+(s.reg 3+32)]', 'else [s.reg 3,s.reg 3+32,q+s.reg 3]'),
     ('Observer.standard', '[]'),
     ('if (a-s.reg 1).toNat < (s.reg 0).toNat then', 'if (a-s.reg 1).toNat ≤ (s.reg 0).toNat then'),
     ('s.mem (s.reg 3+(a-s.reg 1)) else s.mem a', 's.mem (s.reg 3+(a-s.reg 1)) else 0'),
     ('s.mem (s.reg 3+(a-s.reg 1)) else s.mem a', 's.mem (s.reg 3+(a-s.reg 1)+1) else s.mem a'),
     ('(Loc.v 5 0,s.mem.word (s.reg 3) 32 0)', '(Loc.v 5 0,s.mem.word (s.reg 3) 32 1)'),
     ('(Loc.v 5 1,s.mem.word (s.reg 3) 32 1)', '(Loc.v 5 1,s.mem.word (s.reg 3) 32 2)'),
     ('(Loc.v 5 2,s.mem.word (s.reg 3) 32 2)', '(Loc.v 5 2,s.mem.word (s.reg 3) 32 3)'),
     ('(Loc.v 5 3,s.mem.word (s.reg 3) 32 3)', '(Loc.v 5 3,s.mem.word (s.reg 3) 32 4)'),
     ('(Loc.v 5 4,0)', '(Loc.v 5 4,1)'),
     ('(Loc.v 5 5,0)', '(Loc.v 5 5,1)'),
     ('(Loc.v 5 6,0)', '(Loc.v 5 6,1)'),
     ('(Loc.v 5 7,0)', '(Loc.v 5 7,1)'),
     ('(Loc.v 4 0,s.mem.word (s.reg 3+32) 32 0)', '(Loc.v 4 0,s.mem.word (s.reg 3+32) 32 1)'),
     ('(Loc.v 4 1,s.mem.word (s.reg 3+32) 32 1)', '(Loc.v 4 1,s.mem.word (s.reg 3+32) 32 2)'),
     ('(Loc.v 4 2,s.mem.word (s.reg 3+32) 32 2)', '(Loc.v 4 2,s.mem.word (s.reg 3+32) 32 3)'),
     ('(Loc.v 4 3,s.mem.word (s.reg 3+32) 32 3)', '(Loc.v 4 3,s.mem.word (s.reg 3+32) 32 4)'),
     ('(Loc.v 4 4,0)', '(Loc.v 4 4,1)'),
     ('(Loc.v 4 5,0)', '(Loc.v 4 5,1)'),
     ('(Loc.v 4 6,0)', '(Loc.v 4 6,1)'),
     ('(Loc.v 4 7,0)', '(Loc.v 4 7,1)'),
     ('(Loc.v 3 0,s.mem.word (q+s.reg 3) 32 0)', '(Loc.v 3 0,s.mem.word (q+s.reg 3) 32 1)'),
     ('(Loc.v 3 1,s.mem.word (q+s.reg 3) 32 1)', '(Loc.v 3 1,s.mem.word (q+s.reg 3) 32 2)'),
     ('(Loc.v 3 2,s.mem.word (q+s.reg 3) 32 2)', '(Loc.v 3 2,s.mem.word (q+s.reg 3) 32 3)'),
     ('(Loc.v 3 3,s.mem.word (q+s.reg 3) 32 3)', '(Loc.v 3 3,s.mem.word (q+s.reg 3) 32 4)'),
     ('(Loc.v 3 4,0)', '(Loc.v 3 4,1)'),
     ('(Loc.v 3 5,0)', '(Loc.v 3 5,1)'),
     ('(Loc.v 3 6,0)', '(Loc.v 3 6,1)'),
     ('(Loc.v 3 7,0)', '(Loc.v 3 7,1)'),
     ('(Loc.v 2 0,s.mem.word (q+(s.reg 3+32)) 32 0)', '(Loc.v 2 0,s.mem.word (q+(s.reg 3+32)) 32 1)'),
     ('(Loc.v 2 1,s.mem.word (q+(s.reg 3+32)) 32 1)', '(Loc.v 2 1,s.mem.word (q+(s.reg 3+32)) 32 2)'),
     ('(Loc.v 2 2,s.mem.word (q+(s.reg 3+32)) 32 2)', '(Loc.v 2 2,s.mem.word (q+(s.reg 3+32)) 32 3)'),
     ('(Loc.v 2 3,s.mem.word (q+(s.reg 3+32)) 32 3)', '(Loc.v 2 3,s.mem.word (q+(s.reg 3+32)) 32 4)'),
     ('(Loc.v 2 4,0)', '(Loc.v 2 4,1)'),
     ('(Loc.v 2 5,0)', '(Loc.v 2 5,1)'),
     ('(Loc.v 2 6,0)', '(Loc.v 2 6,1)'),
     ('(Loc.v 2 7,0)', '(Loc.v 2 7,1)')]


def large_copy_code_mutations():
    return [('(_code : ∀ a ∈ [s.reg 1,s.reg 1+32,q+s.reg 1,q+(s.reg 1+32)],',
      '(_code : ∀ a ∈ [s.reg 1,s.reg 1+32,q+s.reg 1],'),
     ('∀ i < 518, 32 ≤', '∀ i < 517, 32 ≤'),
     ('∀ i < 518, 32 ≤', '∀ i < 518, 31 ≤')]


def check_large_copy_claims(lean, env):
    check_statement(lean, env, "ProcessorCopyLargeClaims", large_copy_statement_mutations() + large_copy_code_mutations() + [('some (expected,es)', 'some (s,es)'),
     ('∀ e ∈ es, footprint e', '∀ e ∈ es, True'),
     ('∧ (e.rip-base).toNat < 518', '∧ (e.rip-base).toNat < 517')])


def clone_zero_statement_mutations():
    return [('∀ (_image :', '∀ (_fixed : base = 0) (_image :'),
 ('(_image : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)', '(_image : True)'),
 ('(_pc : s.rip = base)', '(_pc : s.rip = base+1)'),
 ('let capacity := s.mem.word (s.reg 7+8) 8 0', 'let capacity := s.mem.word (s.reg 7+8) 4 0'),
 ('let count := s.mem.word (s.reg 7+16) 8 0', 'let count := s.mem.word (s.reg 7+8) 8 0'),
 ('s.reg 4-120,s.reg 4-112,s.reg 4-104,s.reg 4-160]', 's.reg 4-120,s.reg 4-112,s.reg 4-104]'),
 ('(_descriptor : ∀ a ∈ [s.reg 4-8,s.reg 4-16,s.reg 4-24],',
  '(_descriptor : ∀ a ∈ [s.reg 4-8,s.reg 4-16],'),
 ('∀ off ∈ [0,8,16],', '∀ off ∈ [0,8],'),
 ('∀ off ∈ [0,8,16], ∀ j < 8,', '∀ off ∈ [0,8,16], ∀ j < 7,'),
 ('8 ≤ (s.reg 7+BitVec.ofNat 64 off+BitVec.ofNat 64 j-a).toNat',
  '7 ≤ (s.reg 7+BitVec.ofNat 64 off+BitVec.ofNat 64 j-a).toNat'),
 ('(_slots : ∀ i v, ProcessorSlots.bs[i]? = some v → s.mem (base+992+BitVec.ofNat 64 i) = v)',
  '(_slots : True)'),
 ('Observer.standard', '[]'),
 ('let pointer := s.mem.word (s.reg 7+0) 8 0', 'let pointer := s.mem.word (s.reg 7+8) 8 0'),
 ('e.size = 0 ∧ e.isStore = false', 'e.size = 0 ∧ True'),
 ('e.size = 8 ∧ e.addr', 'e.size = 4 ∧ e.addr'),
 ('then stores else readAddresses', 'then readAddresses else stores'),
 ('s.reg 4-104,s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4]',
  's.reg 4-104,s.reg 4-24,s.reg 4-16,s.reg 4-8]'),
 ('(m3.write (s.reg 4-160) 8 [base+83])', '(m3.write (s.reg 4-160) 8 [base+84])'),
 ('.write (s.reg 4-104) 8 [count+s.reg 2]', '.write (s.reg 4-104) 8 [s.reg 2]'),
 ('.write (s.reg 4-8) 8 [s.reg 3]', '.write (s.reg 4-9) 8 [s.reg 3]'),
 ('.write (s.reg 4-16) 8 [s.reg 5]', '.write (s.reg 4-17) 8 [s.reg 5]'),
 ('.write (s.reg 4-24) 8 [s.reg 2]', '.write (s.reg 4-25) 8 [s.reg 2]'),
 ('.write (s.reg 4-152) 8 [pointer]', '.write (s.reg 4-153) 8 [pointer]'),
 ('.write (s.reg 4-144) 8 [capacity]', '.write (s.reg 4-145) 8 [capacity]'),
 ('.write (s.reg 4-136) 8 [count]', '.write (s.reg 4-137) 8 [count]'),
 ('.write (s.reg 4-120) 8 [pointer]', '.write (s.reg 4-121) 8 [pointer]'),
 ('.write (s.reg 4-112) 8 [capacity]', '.write (s.reg 4-113) 8 [capacity]'),
 ('.write (s.reg 4-104) 8 [count]', '.write (s.reg 4-105) 8 [count]'),
 ('(_valid : count.toNat ≤ capacity.toNat)', '(_valid : True)'),
 ('(_zero : s.reg 2 = 0)', '(_sourceBound : s.reg 6 = 0) (_zero : s.reg 2 = 0)'),
 ('if l = 4 then s.reg 4+8', 'if l = 4 then s.reg 4+16'),
 ('(List.range 16).flatMap', '(List.range 15).flatMap'),
 ('(List.range 6).map', '(List.range 5).map'),
 ('Loc.v r (k+2)', 'Loc.v r (k+1)'),
 ('then 0 else\n            setAll', 'then 1 else\n            setAll'),
 ('setAll s.reg', 'setAll (fun _ => 0)'),
 ('(0,pointer)', '(0,capacity)'),
 ('(1,count+s.reg 2)', '(1,s.reg 2)'),
 ('(2,capacity)', '(2,count)'),
 ('(6,s.reg 2)', '(6,s.reg 6)'),
 ('(7,s.reg 4-120)', '(7,s.reg 4-152)'),
 ('(8,pointer)', '(8,capacity)'),
 ('(16,0)', '(16,1)'),
 ('(17,1)', '(17,0)'),
 ('(18,0)', '(18,1)'),
 ('(19,0)', '(19,1)'),
 ('mem := frame', 'mem := s.mem'),
 ('rip := s.mem.word (s.reg 4) 8 0', 'rip := s.mem.word (s.reg 4-8) 8 0')]


def check_clone_zero_claims(lean, env):
    check_statement(lean, env, "ProcessorCloneResumeZeroClaims", [('∀ (_image :', '∀ (_fixed : base = 0) (_image :'),
 ('(_image : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)', '(_image : True)'),
 ('(_pc : s.rip = base+83)', '(_pc : s.rip = base+84)'),
 ('(_accepted : n = q)', '(_accepted : True)'),
 ('(_zero : q = 0)', '(_zero : True)'),
 ('let q := s.mem.word (s.reg 4+128) 8 0', 'let q := s.mem.word (s.reg 4+128) 4 0'),
 ('let n := s.mem.word (s.reg 4+48) 8 0-s.reg 5', 'let n := s.mem.word (s.reg 4+40) 8 0-s.reg 5'),
 ('let n := s.mem.word (s.reg 4+48) 8 0-s.reg 5', 'let n := s.mem.word (s.reg 4+48) 8 0'),
 ('setAll s.reg', 'setAll (fun _ => 0)'),
 ('(0,0)', '(0,1)'),
 ('(1,0)', '(1,1)'),
 ('(16,0)', '(16,1)'),
 ('(19,0)', '(19,1)'),
 ('(18,0)', '(18,1)'),
 ('(17,1)', '(17,0)'),
 ('rip := base+300', 'rip := base+118'),
 ('Observer.standard', '[]'),
 ('Observer.standard 7 u', 'Observer.standard 6 u'),
 ('some (expected,es)', 'some (s,es)'),
 ('e.isStore = false ∧', 'True ∧'),
 ('e.size = 0 ∨ e.size = 8', 'e.size = 0 ∨ e.size = 4'),
 ('[s.reg 4+48,s.reg 4+128,s.reg 4+32]', '[s.reg 4+48,s.reg 4+128]'),
 ('(e.rip-base).toNat < 518', '(e.rip-base).toNat < 517')])
    check_statement(lean, env, "ProcessorCloneZeroClaims", clone_zero_statement_mutations() + clone_reserve_code_mutations() + [('footprint e ∧','True ∧'),('some (expected,es)','some (s,es)')])


def clone_reserve_statement_mutations():
    return [('∀ (_image :', '∀ (_fixed : base = 0) (_image :'),
 ('(_image : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)', '(_image : True)'),
 ('(_pc : s.rip = base)', '(_pc : s.rip = base+1)'),
 ('let capacity := s.mem.word (s.reg 7+8) 8 0', 'let capacity := s.mem.word (s.reg 7+8) 4 0'),
 ('let count := s.mem.word (s.reg 7+16) 8 0', 'let count := s.mem.word (s.reg 7+8) 8 0'),
 ('s.reg 4-120,s.reg 4-112,s.reg 4-104,s.reg 4-160]', 's.reg 4-120,s.reg 4-112,s.reg 4-104]'),
 ('(_descriptor : ∀ a ∈ [s.reg 4-8,s.reg 4-16,s.reg 4-24],',
  '(_descriptor : ∀ a ∈ [s.reg 4-8,s.reg 4-16],'),
 ('∀ off ∈ [0,8,16],', '∀ off ∈ [0,8],'),
 ('∀ off ∈ [0,8,16], ∀ j < 8,', '∀ off ∈ [0,8,16], ∀ j < 7,'),
 ('8 ≤ (s.reg 7+BitVec.ofNat 64 off+BitVec.ofNat 64 j-a).toNat',
  '7 ≤ (s.reg 7+BitVec.ofNat 64 off+BitVec.ofNat 64 j-a).toNat'),
 ('(_slots : ∀ i v, ProcessorSlots.bs[i]? = some v → s.mem (base+992+BitVec.ofNat 64 i) = v)',
  '(_slots : True)'),
 ('(_room : count.toNat ≤ capacity.toNat ∧', '(_room : True ∧'),
 ('(s.reg 2).toNat ≤ capacity.toNat-count.toNat', '(s.reg 2).toNat ≤ capacity.toNat'),
 ('Observer.standard', '[]')]


def clone_reserve_code_mutations():
    return [('(_stack : 160 ≤', '(_stack : 152 ≤'),
 ('(s.reg 4).toNat < 2^63', '(s.reg 4).toNat < 2^64'),
 ('(s.reg 15).toNat ≤ (s.reg 4).toNat-152', '(s.reg 15).toNat ≤ (s.reg 4).toNat-144'),
 ('∀ i < 518, 8 ≤', '∀ i < 517, 8 ≤'),
 ('∀ i < 518, 8 ≤', '∀ i < 518, 7 ≤'),
 ('∀ i < 177, 8 ≤', '∀ i < 176, 8 ≤'),
 ('∀ i < 177, 8 ≤', '∀ i < 177, 7 ≤')]


def check_clone_reserve_claims(lean, env):
    check_statement(lean, env, "ProcessorCloneReserveClaims", clone_reserve_statement_mutations() + clone_reserve_code_mutations() + [('setAll entered.reg', 'setAll s.reg'),
 ('(0,capacity-count)', '(0,capacity)'),
 ('(1,count)', '(1,count+s.reg 2)'),
 ('(2,capacity)', '(2,count)'),
 ('(4,s.reg 4-152)', '(4,s.reg 4-160)'),
 ('(.carry 64)', '(.carry 32)'),
 ('(.ovfAdd 64)', '(.ovfSub 64)'),
 ('(17,W.ofBool', '(18,W.ofBool'),
 ('(count+s.reg 2) 63 1', '(count+s.reg 2) 62 1'),
 ('mem := (ProcessorCloneEnter.memory base s).write (s.reg 4-104) 8 [count+s.reg 2]',
  'mem := (ProcessorCloneEnter.memory base s).write (s.reg 4-112) 8 [count+s.reg 2]'),
 ('8 [count+s.reg 2]', '8 [s.reg 2]'),
 ('rip := base+83', 'rip := base+84'),
 ('some (expected,es)', 'some (s,es)'),
 ('(e.rip-base).toNat < 518', '(e.rip-base).toNat < 517'),
 ('(e.rip-(base+992)).toNat < 24', '(e.rip-(base+992)).toNat < 23'),
 ('e.addr ∈ if e.isStore then stores else [s.reg 7,s.reg 7+8,s.reg 7+16]',
  'e.addr ∈ if e.isStore then stores else [s.reg 7,s.reg 7+8]'),
 ('if e.isStore then e.addr = entered.reg 7+16', 'if e.isStore then e.addr = entered.reg 7+8'),
 ('[entered.reg 7+16,entered.reg 7+8,entered.reg 4]', '[entered.reg 7+16,entered.reg 7+8]')])


def check_clone_resume_claims(lean, env):
    check_statement(lean, env, "ProcessorCloneResumeClaims", [('∀ (_image :', '∀ (_fixed : base = 0) (_image :'),
 ('(_image : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)', '(_image : True)'),
 ('(_pc : s.rip = base+83)', '(_pc : s.rip = base+84)'),
 ('(_accepted : n = q)', '(_accepted : True)'),
 ('(_nonzero : q ≠ 0)', '(_nonzero : True)'),
 ('let q := s.mem.word (s.reg 4+128) 8 0', 'let q := s.mem.word (s.reg 4+128) 4 0'),
 ('let n := s.mem.word (s.reg 4+48) 8 0-s.reg 5', 'let n := s.mem.word (s.reg 4+40) 8 0-s.reg 5'),
 ('let n := s.mem.word (s.reg 4+48) 8 0-s.reg 5', 'let n := s.mem.word (s.reg 4+48) 8 0'),
 ('let p := s.mem.word (s.reg 4+32) 8 0', 'let p := s.mem.word (s.reg 4+40) 8 0'),
 ('setAll s.reg', 'setAll (fun _ => 0)'),
 ('(0,n <<< (3 : Nat))', '(0,n <<< (2 : Nat))'),
 ('(1,s.reg 5*8+(p+0))', '(1,s.reg 5*4+(p+0))'),
 ('(7,p)', '(7,q)'),
 ('(16,W.ext n 61 1)', '(16,W.ext n 62 1)'),
 ('(17,W.ofBool (n <<< (3 : Nat)=0))', '(17,W.ofBool (n <<< (2 : Nat)=0))'),
 ('(18,W.ext (n <<< (3 : Nat)) 63 1)', '(18,W.ext (n <<< (3 : Nat)) 62 1)'),
 ('(19,u 7 19)', '(19,0)'),
 ('(19,u 7 19)', '(19,u 6 19)'),
 ('mem := s.mem', 'mem := fun _ => 0'),
 ('rip := base+131', 'rip := base+132'),
 ('Observer.standard', '[]'),
 ('Observer.standard 10 u', 'Observer.standard 9 u'),
 ('some (expected,es)', 'some (s,es)'),
 ('e.isStore = false ∧', 'True ∧'),
 ('e.size = 0 ∨ e.size = 8', 'e.size = 0 ∨ e.size = 4'),
 ('[s.reg 4+48,s.reg 4+128,s.reg 4+32]', '[s.reg 4+48,s.reg 4+128]'),
 ('(e.rip-base).toNat < 518', '(e.rip-base).toNat < 517')])


def clone_within_statement_mutations():
    return clone_reserve_statement_mutations() + [('let pointer := s.mem.word (s.reg 7+0) 8 0', 'let pointer := s.mem.word (s.reg 7+8) 8 0'),
 ('let size := (s.reg 2).toNat*8', 'let size := (s.reg 2).toNat*4'),
 ('let dst := count*8+(pointer+0)', 'let dst := count*4+(pointer+0)'),
 ('(_lo : 1 ≤', '(_lo : 0 ≤'),
 ('(_hi : (s.reg 2).toNat ≤ 16)', '(_hi : (s.reg 2).toNat ≤ 17)'),
 ('(_copyStack : ∀ a ∈ [s.reg 4-120,s.reg 4-112,s.reg 4-104,s.reg 4-16,s.reg 4-8,s.reg 4],',
  '(_copyStack : ∀ a ∈ [s.reg 4-120,s.reg 4-112,s.reg 4-104,s.reg 4-16,s.reg 4-8],'),
 ('∀ j < 8, size ≤', '∀ j < 7, size ≤'),
 ('(_source : ∀ j < size,', '(_source : ∀ j < size-1,'),
 ('8 ≤ (s.reg 6+BitVec.ofNat 64 j-a)', '7 ≤ (s.reg 6+BitVec.ofNat 64 j-a)'),
 ('e.size = 0 ∧ e.isStore = false', 'e.size = 0 ∧ True'),
 ('e.size = 8 ∧ e.addr', 'e.size = 4 ∧ e.addr'),
 ('then stores else readAddresses', 'then readAddresses else stores'),
 ('0 < e.size ∧ e.size ≤ 32', '0 ≤ e.size ∧ e.size ≤ 32'),
 ('0 < e.size ∧ e.size ≤ 32', '0 < e.size ∧ e.size ≤ 64'),
 ('if e.isStore then dst else s.reg 6', 'if e.isStore then s.reg 6 else dst'),
 ('.toNat+e.size ≤ size', '.toNat ≤ size'),
 ('s.reg 4-104,s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4]',
  's.reg 4-104,s.reg 4-24,s.reg 4-16,s.reg 4-8]'),
 ('out.reg 4 = s.reg 4+8', 'out.reg 4 = s.reg 4'),
 ('out.rip = s.mem.word (s.reg 4) 8 0', 'out.rip = s.mem.word (s.reg 4-8) 8 0'),
 ('out.reg 0 = pointer', 'out.reg 0 = dst'),
 ('out.reg 2 = capacity', 'out.reg 2 = count'),
 ('out.reg 1 = count+s.reg 2', 'out.reg 1 = s.reg 2'),
 ('out.reg 5 = s.reg 5', 'out.reg 5 = count'),
 ('out.reg 3 = s.reg 3', 'out.reg 3 = s.reg 6'),
 ('if (a-dst).toNat < size', 'if (a-dst).toNat ≤ size'),
 ('s.mem (s.reg 6+(a-dst))', 's.mem (s.reg 6+(a-dst)+1)'),
 ('else frame a', 'else s.mem a'),
 ('(m3.write (s.reg 4-160) 8 [base+83])', '(m3.write (s.reg 4-160) 8 [base+84])'),
 ('.write (s.reg 4-104) 8 [count+s.reg 2]', '.write (s.reg 4-104) 8 [s.reg 2]'),
 ('.write (s.reg 4-8) 8 [s.reg 3]', '.write (s.reg 4-9) 8 [s.reg 3]'),
 ('.write (s.reg 4-16) 8 [s.reg 5]', '.write (s.reg 4-17) 8 [s.reg 5]'),
 ('.write (s.reg 4-24) 8 [s.reg 2]', '.write (s.reg 4-25) 8 [s.reg 2]'),
 ('.write (s.reg 4-152) 8 [pointer]', '.write (s.reg 4-153) 8 [pointer]'),
 ('.write (s.reg 4-144) 8 [capacity]', '.write (s.reg 4-145) 8 [capacity]'),
 ('.write (s.reg 4-136) 8 [count]', '.write (s.reg 4-137) 8 [count]'),
 ('.write (s.reg 4-120) 8 [pointer]', '.write (s.reg 4-121) 8 [pointer]'),
 ('.write (s.reg 4-112) 8 [capacity]', '.write (s.reg 4-113) 8 [capacity]'),
 ('.write (s.reg 4-104) 8 [count]', '.write (s.reg 4-105) 8 [count]')]


def clone_within_code_mutations():
    return clone_reserve_code_mutations() + [('(_copyCode : ∀ i < 518,', '(_copyCode : ∀ i < 517,'),
 ('size ≤ (base+BitVec.ofNat 64 i-dst)', 'size-1 ≤ (base+BitVec.ofNat 64 i-dst)')]


def check_clone_within_claims(lean, env):
    check_statement(lean, env, "ProcessorCloneWithinClaims", clone_within_statement_mutations() + clone_within_code_mutations() + [('some (out,es)', 'some (s,es)'),
 ('footprint e ∧', 'True ∧'),
 ('ProcessorCopyBody.Outcome base (ProcessorCloneResume.output base (ProcessorCloneReserve.output '
  'base s) v) out ∧',
  'True ∧')])


def clone_enter_statement_mutations():
    return [('∀ (_image :', '∀ (_fixed : base = 0) (_image :'),
 ('(_image : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)', '(_image : True)'),
 ('(_pc : s.rip = base)', '(_pc : s.rip = base+1)'),
 ('let pointer := s.mem.word (s.reg 7+0) 8 0', 'let pointer := s.mem.word (s.reg 7+8) 8 0'),
 ('let capacity := s.mem.word (s.reg 7+8) 8 0', 'let capacity := s.mem.word (s.reg 7+8) 4 0'),
 ('let count := s.mem.word (s.reg 7+16) 8 0', 'let count := s.mem.word (s.reg 7+8) 8 0'),
 ('.write (s.reg 4-8) 8 [s.reg 3]', '.write (s.reg 4-9) 8 [s.reg 3]'),
 ('.write (s.reg 4-8) 8 [s.reg 3]', '.write (s.reg 4-8) 8 [0]'),
 ('.write (s.reg 4-16) 8 [s.reg 5]', '.write (s.reg 4-17) 8 [s.reg 5]'),
 ('.write (s.reg 4-16) 8 [s.reg 5]', '.write (s.reg 4-16) 8 [0]'),
 ('.write (s.reg 4-24) 8 [s.reg 2]', '.write (s.reg 4-25) 8 [s.reg 2]'),
 ('.write (s.reg 4-24) 8 [s.reg 2]', '.write (s.reg 4-24) 8 [0]'),
 ('.write (s.reg 4-152) 8 [pointer]', '.write (s.reg 4-153) 8 [pointer]'),
 ('.write (s.reg 4-152) 8 [pointer]', '.write (s.reg 4-152) 8 [0]'),
 ('.write (s.reg 4-144) 8 [capacity]', '.write (s.reg 4-145) 8 [capacity]'),
 ('.write (s.reg 4-144) 8 [capacity]', '.write (s.reg 4-144) 8 [0]'),
 ('.write (s.reg 4-136) 8 [count]', '.write (s.reg 4-137) 8 [count]'),
 ('.write (s.reg 4-136) 8 [count]', '.write (s.reg 4-136) 8 [0]'),
 ('.write (s.reg 4-120) 8 [pointer]', '.write (s.reg 4-121) 8 [pointer]'),
 ('.write (s.reg 4-120) 8 [pointer]', '.write (s.reg 4-120) 8 [0]'),
 ('.write (s.reg 4-112) 8 [capacity]', '.write (s.reg 4-113) 8 [capacity]'),
 ('.write (s.reg 4-112) 8 [capacity]', '.write (s.reg 4-112) 8 [0]'),
 ('.write (s.reg 4-104) 8 [count]', '.write (s.reg 4-105) 8 [count]'),
 ('.write (s.reg 4-104) 8 [count]', '.write (s.reg 4-104) 8 [0]'),
 ('setAll s.reg', 'setAll (fun _ => 0)'),
 ('(0,capacity)', '(0,pointer)'),
 ('(3,s.reg 6)', '(3,s.reg 7)'),
 ('(4,s.reg 4-160)', '(4,s.reg 4-152)'),
 ('(5,count)', '(5,capacity)'),
 ('(6,s.reg 2)', '(6,s.reg 3)'),
 ('(7,s.reg 4-120)', '(7,s.reg 4-152)'),
 ('(8,pointer)', '(8,capacity)'),
 ('(.borrow 64)', '(.borrow 32)'),
 ('(.ovfSub 64)', '(.ovfAdd 64)'),
 ('(17,W.ofBool', '(18,W.ofBool'),
 ('(s.reg 4-152-s.reg 15) 63 1', '(s.reg 4-152-s.reg 15) 62 1'),
 ('mem := m3.write (s.reg 4-160) 8 [base+83]', 'mem := m3.write (s.reg 4-152) 8 [base+83]'),
 ('mem := m3.write (s.reg 4-160) 8 [base+83]', 'mem := m3.write (s.reg 4-160) 8 [base+84]'),
 ('rip := base+992', 'rip := base+993'),
 ('s.reg 4-120,s.reg 4-112,s.reg 4-104,s.reg 4-160]', 's.reg 4-120,s.reg 4-112,s.reg 4-104]'),
 ('e.size = 0 ∧ e.isStore = false', 'e.size = 0 ∧ True'),
 ('e.size = 8 ∧ e.addr', 'e.size = 4 ∧ e.addr'),
 ('if e.isStore then stores', 'if !e.isStore then stores'),
 ('then stores else [s.reg 7,s.reg 7+8,s.reg 7+16]', 'then stores else [s.reg 7,s.reg 7+8]'),
 ('(_descriptor : ∀ a ∈ [s.reg 4-8,s.reg 4-16,s.reg 4-24],',
  '(_descriptor : ∀ a ∈ [s.reg 4-8,s.reg 4-16],'),
 ('∀ off ∈ [0,8,16],', '∀ off ∈ [0,8],'),
 ('∀ off ∈ [0,8,16], ∀ j < 8,', '∀ off ∈ [0,8,16], ∀ j < 7,'),
 ('8 ≤ (s.reg 7+BitVec.ofNat 64 off+BitVec.ofNat 64 j-a).toNat',
  '7 ≤ (s.reg 7+BitVec.ofNat 64 off+BitVec.ofNat 64 j-a).toNat'),
 ('Observer.standard', '[]')]


def clone_enter_room_mutations():
    return [('(_room : 160 ≤', '(_room : 152 ≤'),
 ('(s.reg 4).toNat < 2^63', '(s.reg 4).toNat < 2^64'),
 ('(s.reg 15).toNat ≤ (s.reg 4).toNat-152', '(s.reg 15).toNat ≤ (s.reg 4).toNat-144'),
 ('∀ i < 518, 8 ≤', '∀ i < 517, 8 ≤'),
 ('∀ i < 518, 8 ≤', '∀ i < 518, 7 ≤')]


def check_clone_enter_claims(lean, env):
    check_statement(lean, env, "ProcessorCloneEnterClaims", clone_enter_statement_mutations() + clone_enter_room_mutations() + [('some (expected,es)', 'some (s,es)'),
 ('footprint e ∧', 'True ∧'),
 ('(e.rip-base).toNat < 518', '(e.rip-base).toNat < 517')])


def check_copy_select_claims(lean, env):
    check_statement(lean, env, "ProcessorCopySelectClaims", [('∀ (_image :', '∀ (_fixed : base = 0) (_image :'),
     ('(_image : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)', '(_image : True)'),
     ('(_pc : s.rip = base+131)', '(_pc : s.rip = base+132)'),
     ('(_lo : 8 ≤', '(_lo : 7 ≤'),
     ('≤ 16 then 157', '≤ 17 then 157'),
     ('≤ 32 then 464', '≤ 31 then 464'),
     ('≤ 64 then 491', '≤ 63 then 491'),
     ('then 491 else 361', 'then 491 else 362'),
     ('≤ 16 then 7', '≤ 15 then 7'),
     ('≤ 32 then 32 else 64', '≤ 31 then 32 else 64'),
     ('then 7 else', 'then 8 else'),
     ('then 32 else 64', 'then 32 else 63'),
     ('setAll s.reg', 'setAll (fun _ => 0)'),
     ('(.borrow 64)', '(.borrow 32)'),
     ('(.ovfSub 64)', '(.ovfAdd 64)'),
     ('(17,W.ofBool', '(18,W.ofBool'),
     ('(s.reg 0-bound) 0 64', '(s.reg 0-bound) 0 32'),
     ('(64-1) 1', '(64-2) 1'),
     ('mem := s.mem', 'mem := fun _ => 0'),
     ('base+BitVec.ofNat 64 target', 'base+BitVec.ofNat 64 (target+1)'),
     ('Observer.standard', '[]'),
     ('some (expected,es)', 'some (s,es)'),
     ('e.size = 0 ∧ e.isStore = false', 'e.size = 0 ∧ True'),
     ('e.size = 0 ∧ e.isStore = false', 'e.size ≤ 8 ∧ e.isStore = false'),
     ('∧ (e.rip-base).toNat < 518', '∧ (e.rip-base).toNat < 517')])


def copy_body_statement_mutations():
    return [('∀ (_lo :', '∀ (_fixed : base = 0) (_lo :'),
     ('(_lo : 8 ≤', '(_lo : 7 ≤'),
     ('(_hi : (s.reg 0).toNat ≤ 128)', '(_hi : (s.reg 0).toNat ≤ 129)'),
     ('(_image : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)', '(_image : True)'),
     ('(_pc : s.rip = base+131)', '(_pc : s.rip = base+132)'),
     ('≤ 16 then ProcessorCopy.output', '≤ 17 then ProcessorCopy.output'),
     ('≤ 32 then ProcessorCopyVector.output', '≤ 31 then ProcessorCopyVector.output'),
     ('≤ 64 then ProcessorCopyVector.output', '≤ 63 then ProcessorCopyVector.output'),
     ('ProcessorCopyVector.output base false chosen', 'ProcessorCopyVector.output base true chosen'),
     ('ProcessorCopyVector.output base true chosen', 'ProcessorCopyVector.output base false chosen'),
     ('ProcessorCopyLarge.output base chosen', 'ProcessorCopyVector.output base true chosen'),
     ('(_stack : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152],',
      '(_stack : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144],'),
     ('∀ j < 8, (s.reg 0).toNat ≤', '∀ j < 7, (s.reg 0).toNat ≤'),
     ('(a+BitVec.ofNat 64 j-s.reg 1).toNat)', '(a+BitVec.ofNat 64 j-s.reg 3).toNat)'),
     ('out = ProcessorCopyReturn.output copied ∧', 'out = copied ∧'),
     ('out.reg 4 = s.reg 4+160', 'out.reg 4 = s.reg 4+152'),
     ('out.rip = s.mem.word (s.reg 4+152) 8 0', 'out.rip = s.mem.word (s.reg 4+144) 8 0'),
     ('out.reg 0 = s.mem.word (s.reg 4+32) 8 0', 'out.reg 0 = s.mem.word (s.reg 4+32) 4 0'),
     ('out.reg 2 = s.mem.word (s.reg 4+40) 8 0', 'out.reg 2 = s.mem.word (s.reg 4+32) 8 0'),
     ('out.reg 1 = s.mem.word (s.reg 4+48) 8 0', 'out.reg 1 = s.mem.word (s.reg 4+40) 8 0'),
     ('out.reg 5 = s.mem.word (s.reg 4+136) 8 0', 'out.reg 5 = s.mem.word (s.reg 4+144) 8 0'),
     ('out.reg 3 = s.mem.word (s.reg 4+144) 8 0', 'out.reg 3 = s.mem.word (s.reg 4+136) 8 0'),
     ('if (a-s.reg 1).toNat < (s.reg 0).toNat then', 'if (a-s.reg 1).toNat ≤ (s.reg 0).toNat then'),
     ('s.mem (s.reg 3+(a-s.reg 1)) else s.mem a', 's.mem (s.reg 3+(a-s.reg 1)+1) else s.mem a'),
     ('s.mem (s.reg 3+(a-s.reg 1)) else s.mem a', 's.mem (s.reg 3+(a-s.reg 1)) else 0'),
     ('e.size = 0 ∧ e.isStore = false', 'e.size = 0 ∧ True'),
     ('0 < e.size ∧ e.size ≤ 32', '0 ≤ e.size ∧ e.size ≤ 32'),
     ('0 < e.size ∧ e.size ≤ 32', '0 < e.size ∧ e.size ≤ 64'),
     ('if e.isStore then s.reg 1 else s.reg 3', 'if e.isStore then s.reg 3 else s.reg 1'),
     ('.toNat+e.size ≤ (s.reg 0).toNat', '.toNat ≤ (s.reg 0).toNat'),
     ('e.isStore = false ∧ (e.size = 0', 'True ∧ (e.size = 0'),
     ('e.size = 0 ∨ e.size = 8', 'e.size = 0 ∨ e.size = 4'),
     ('e.addr ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152]',
      'e.addr ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144]'),
     ('Observer.standard', '[]')]


def copy_body_code_mutations():
    return [('(_code : ∀ i < 518,', '(_code : ∀ i < 517,'),
     ('(_code : ∀ i < 518, (s.reg 0).toNat ≤', '(_code : ∀ i < 518, (s.reg 0).toNat-1 ≤'),
     ('(base+BitVec.ofNat 64 i-s.reg 1).toNat)', '(base+BitVec.ofNat 64 i-s.reg 3).toNat)')]


def check_copy_body_claims(lean, env):
    check_statement(lean, env, "ProcessorCopyBodyClaims", copy_body_statement_mutations() + copy_body_code_mutations() + [('some (out,es)', 'some (s,es)'),
     ('∀ e ∈ es, footprint e', '∀ e ∈ es, True'),
     ('∧ (e.rip-base).toNat < 518', '∧ (e.rip-base).toNat < 517')])


def copy_finish_statement_mutations():
    # The return replaces RDX and RIP; the block statements protect those
    # intermediate effects, which are not observable in this final state.
    overwritten = {"(2,s.mem.word (q+s.reg 3) 8 0)", "rip := base+300"}
    common = [(a, b) for a, b in copy_statement_mutations() if a not in overwritten]
    return common + [('(_stack : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152],',
      '(_stack : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144],'),
     ('∀ j < 8, (s.reg 0).toNat ≤', '∀ j < 7, (s.reg 0).toNat ≤'),
     ('(a+BitVec.ofNat 64 j-s.reg 1).toNat)', '(a+BitVec.ofNat 64 j-s.reg 3).toNat)'),
     ('out = ProcessorCopyReturn.output copied ∧', 'out = ProcessorCopyReturn.output s ∧'),
     ('out.reg 4 = s.reg 4+160', 'out.reg 4 = s.reg 4+152'),
     ('out.rip = s.mem.word (s.reg 4+152) 8 0', 'out.rip = s.mem.word (s.reg 4+144) 8 0'),
     ('out.reg 0 = s.mem.word (s.reg 4+32) 8 0', 'out.reg 0 = s.mem.word (s.reg 4+32) 4 0'),
     ('out.reg 2 = s.mem.word (s.reg 4+40) 8 0', 'out.reg 2 = s.mem.word (s.reg 4+32) 8 0'),
     ('out.reg 1 = s.mem.word (s.reg 4+48) 8 0', 'out.reg 1 = s.mem.word (s.reg 4+40) 8 0'),
     ('out.reg 5 = s.mem.word (s.reg 4+136) 8 0', 'out.reg 5 = s.mem.word (s.reg 4+144) 8 0'),
     ('out.reg 3 = s.mem.word (s.reg 4+144) 8 0', 'out.reg 3 = s.mem.word (s.reg 4+136) 8 0'),
     ('e.isStore = false ∧ (e.size = 0', 'True ∧ (e.size = 0'),
     ('e.size = 0 ∨ e.size = 8', 'e.size = 0 ∨ e.size = 4'),
     ('e.addr ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152]',
      'e.addr ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144]')]


def check_copy_finish_claims(lean, env):
    check_statement(lean, env, "ProcessorCopyFinishClaims", copy_finish_statement_mutations() + copy_code_mutations() + [('some (out,es)', 'some (s,es)'),
     ('∀ e ∈ es, footprint e', '∀ e ∈ es, True'),
     ('∧ (e.rip-base).toNat < 518', '∧ (e.rip-base).toNat < 517')])


def copy_return_statement_mutations():
    return [('∀ (_image :', '∀ (_fixed : base = 0) (_image :'),
     ('(_image : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)', '(_image : True)'),
     ('(_pc : s.rip = base+300)', '(_pc : s.rip = base+299)'),
     ('let saved := setAll s.reg', 'let saved := setAll (fun _ => 0)'),
     ('(0,s.mem.word (s.reg 4+32) 8 0)', '(0,s.mem.word (s.reg 4+32) 4 0)'),
     ('(2,s.mem.word (s.reg 4+40) 8 0)', '(2,s.mem.word (s.reg 4+32) 8 0)'),
     ('(1,s.mem.word (s.reg 4+48) 8 0)', '(1,s.mem.word (s.reg 4+40) 8 0)'),
     ('(5,s.mem.word (s.reg 4+136) 8 0)', '(5,s.mem.word (s.reg 4+144) 8 0)'),
     ('(3,s.mem.word (s.reg 4+144) 8 0)', '(3,s.mem.word (s.reg 4+136) 8 0)'),
     ('List.range 16', 'List.range 15'),
     ('List.range 6', 'List.range 5'),
     ('32+8*r+(j+2)', '32+8*r+(j+1)'),
     ('if l = 4 then s.reg 4+160', 'if l = 4 then s.reg 4+152'),
     ('if l ∈ cleared then 0 else saved l', 'if l ∈ cleared then 1 else saved l'),
     ('if l ∈ cleared then 0 else saved l', 'if l ∈ cleared then 0 else 0'),
     ('mem := s.mem', 'mem := fun _ => 0'),
     ('rip := s.mem.word (s.reg 4+152) 8 0', 'rip := s.mem.word (s.reg 4+144) 8 0'),
     ('rip := s.mem.word (s.reg 4+152) 8 0', 'rip := s.mem.word (s.reg 4+152) 4 0'),
     ('fun e => e.isStore = false ∧', 'fun e => True ∧'),
     ('e.size = 0 ∨ e.size = 8', 'e.size = 0 ∨ e.size = 4'),
     ('e.addr ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152]',
      'e.addr ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144]'),
     ('Observer.standard', '[]')]


def check_copy_return_claims(lean, env):
    check_statement(lean, env, "ProcessorCopyReturnClaims", copy_return_statement_mutations() + [('some (expected,es)', 'some (s,es)'),
     ('∀ e ∈ es, footprint e', '∀ e ∈ es, True'),
     ('∧ (e.rip-base).toNat < 518', '∧ (e.rip-base).toNat < 517')])


def slots_allocate_statement_mutations():
    """Protect the actual allocation path and saved state at each model boundary."""
    return [
        ('∀ (_empty :', '∀ (_fixed : base = 0) (_empty :'),
        ('s.mem.word (s.reg 7+16) 8 0 = 0', 's.mem.word (s.reg 7+16) 8 0 = 1'),
        ('s.mem.word (s.reg 7+8) 8 0 = 0', 'True'),
        ('0 < (s.reg 6).toNat', '0 ≤ (s.reg 6).toNat'),
        ('≤ 128)', '≤ 129)'),
        ('(_stack : 64 ≤', '(_stack : 63 ≤'),
        ('< 2^63 ∧', '< 2^64 ∧'),
        ('(s.reg 4).toNat-56)', '(s.reg 4).toNat-48)'),
        ('let wb := base-21808', 'let wb := base-21800'),
        ('let hb := wb+48-3872', 'let hb := wb+47-3872'),
        ('let hb := wb+48-3872', 'let hb := wb+48-3864'),
        ('let entered := ProcessorSlots.growthOutput base s', 'let entered := s'),
        ('let inner := ProcessorResizeOrAbort.entryOutput wb entered', 'let inner := entered'),
        ('let m := inner.mem', 'let m := entered.mem'),
        ('let t := inner.reg 14+(hb+268825280)', 'let t := inner.reg 15+(hb+268825280)'),
        ('let t := inner.reg 14+(hb+268825280)', 'let t := inner.reg 14+(hb+268825288)'),
        ('let h := m.word t 8 0', 'let h := m.word t 4 0'),
        ('(inner.reg 1).toNat*8', '(inner.reg 1).toNat*4'),
        ('+15) >>> 4', '+7) >>> 4'),
        ('+15) >>> 4', '+15) >>> 3'),
        ('let p := m.word (k*8+(h+32)) 8 0', 'let p := m.word (k*8+(h+24)) 8 0'),
        ('let b := m.word (p+16) 8 0', 'let b := m.word (p+8) 8 0'),
        ('let nxt := m.word b 8 0', 'let nxt := m.word b 4 0'),
        ('let used := m.word (p+24) 8 0', 'let used := m.word (p+16) 8 0'),
        ('(_loaded : ∀ i v, ProcessorSlots.bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)', '(_loaded : True)'),
        ('(_pc : s.rip = base)', '(_pc : s.rip = base+1)'),
        ('(_pointer : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24],', '(_pointer : ∀ a ∈ [s.reg 4-16,s.reg 4-8],'),
        ('(_wrapperLoaded : ∀ i v, ProcessorResizeOrAbort.bs[i]? = some v → entered.mem (wb+BitVec.ofNat 64 i) = v)', '(_wrapperLoaded : True)'),
        ('(_resizeLoaded : ∀ i v, ProcessorResizeEnter.bs[i]? = some v → m (wb+48+BitVec.ofNat 64 i) = v)', '(_resizeLoaded : True)'),
        ('(_heapLoaded : ∀ i v, ProcessorHeap.bs[i]? = some v → m (hb+BitVec.ofNat 64 i) = v)', '(_heapLoaded : True)'),
        ('(_local : h ≠ 0)', '(_local : True)'),
        ('(_page : p ≠ 0)', '(_page : True)'),
        ('(_block : b ≠ 0)', '(_block : True)'),
        ('(_ret : ∀ a ∈ [p+16,p+24],', '(_ret : ∀ a ∈ [p+16],'),
        ('(_ret : ∀ a ∈ [p+16,p+24], ∀ j < 8,', '(_ret : ∀ a ∈ [p+16,p+24], ∀ j < 7,'),
        ('(_keepReturn : ∀ a ∈ [p+16,p+24],', '(_keepReturn : ∀ a ∈ [p+16],'),
        ('(s.reg 4-48+BitVec.ofNat 64 j-a).toNat)', '(s.reg 4-40+BitVec.ofNat 64 j-a).toNat)'),
        ('(_savedSeparate : ∀ a ∈ [s.reg 4-64,p+16,p+24],', '(_savedSeparate : ∀ a ∈ [p+16,p+24],'),
        ('(_savedSeparate : ∀ a ∈ [s.reg 4-64,p+16,p+24],', '(_savedSeparate : ∀ a ∈ [s.reg 4-64,p+16],'),
        ('∀ b ∈ [s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4,s.reg 7+16],', '∀ b ∈ [s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4],'),
        ('∀ j < 8, 8 ≤ (b+', '∀ j < 7, 8 ≤ (b+'),
        ('Observer.standard', '[]'),
        ('[0,1,2,4,6,7,8,9,10,16,17,18,19]', '[0,1,2,4,6,7,8,9,10,14,16,17,18,19]'),
        ('else [s.reg 7+16,s.reg 7+8,s.reg 7]', 'else [s.reg 7+16,s.reg 7+8]'),
        ('∧ (e.rip-base).toNat < 126)', '∧ (e.rip-base).toNat < 125)'),
        ('e.addr = entered.reg 4-16', 'e.addr = entered.reg 4-8'),
        ('(e.size = 0 ∧ (e.rip-(wb+48)).toNat < 172)', '(e.size = 8 ∧ (e.rip-(wb+48)).toNat < 172)'),
        ('(e.rip-(wb+48)).toNat < 172', '(e.rip-(wb+48)).toNat < 171'),
        ('if e.isStore then e.addr ∈ [p+16,p+24]', 'if e.isStore then True'),
        ('else e.addr ∈ [t,k*8+(h+32),p+16,b,p+24,inner.reg 4]', 'else True'),
        ('(e.rip-hb).toNat < 392', '(e.rip-hb).toNat < 391'),
        ('e.addr = entered.reg 4)', 'e.addr = entered.reg 4+8)'),
        ('(m.write (p+16) 8 [nxt])', '(m.write (p+16) 4 [nxt])'),
        ('.write (p+24) 8 [used+1]', '.write (p+24) 8 [used+2]'),
    ]


def check_slots_allocate_claims(lean, env):
    check_statement(lean, env, "ProcessorSlotsAllocatedClaims", slots_allocate_statement_mutations() + [
        ('(_entryCode : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48],', '(_entryCode : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24],'),
        ('(_entryCode : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48], ∀ i < 177,', '(_entryCode : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48], ∀ i < 176,'),
        ('(_wrapperCode : ∀ i < 39, 8 ≤', '(_wrapperCode : ∀ i < 38, 8 ≤'),
        ('(_wrapperCode : ∀ i < 39, 8 ≤', '(_wrapperCode : ∀ i < 39, 7 ≤'),
        ('(wb+48).toNat+172 ≤', '(wb+48).toNat+171 ≤'),
        ('(_heapCode : ∀ a ∈ [p+16,p+24],', '(_heapCode : ∀ a ∈ [p+16],'),
        ('∀ i < 392, 8 ≤', '∀ i < 391, 8 ≤'),
        ('∀ i < 392, 8 ≤', '∀ i < 392, 7 ≤'),
        ('(_keepWrapper : ∀ a ∈ [p+16,p+24],', '(_keepWrapper : ∀ a ∈ [p+16],'),
        ('(_keepWrapper : ∀ a ∈ [p+16,p+24], ∀ i < 39,', '(_keepWrapper : ∀ a ∈ [p+16,p+24], ∀ i < 38,'),
        ('returned.reg 0 = b', 'returned.reg 0 = p'),
        ('returned.rip = base+126', 'returned.rip = base+125'),
        ('returned.reg 4 = entered.reg 4+8', 'returned.reg 4 = entered.reg 4+16'),
        ('returned.mem.word a 8 0 = entered.mem.word a 8 0', 'returned.mem.word a 4 0 = entered.mem.word a 8 0'),
        ('returned.mem.word a 8 0 = entered.mem.word a 8 0', 'returned.mem.word a 8 0 = s.mem.word a 8 0'),
        ('(returned.reg 6).toNat = max 4 (s.reg 6).toNat*8', '(returned.reg 6).toNat = (s.reg 6).toNat*8'),
        ('(returned.reg 6).toNat = max 4 (s.reg 6).toNat*8', '(returned.reg 6).toNat = max 4 (s.reg 6).toNat*4'),
        ('∀ e ∈ es, entryAccess e ∨ wrapperAccess e', '∀ e ∈ es, True'),
    ])
    check_statement(lean, env, "ProcessorSlotsAllocateClaims", slots_allocate_statement_mutations() + [
        ('(_entryCode : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48],', '(_entryCode : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24],'),
        ('(_entryCode : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48], ∀ i < 177,', '(_entryCode : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48], ∀ i < 176,'),
        ('(_wrapperCode : ∀ i < 39, 8 ≤', '(_wrapperCode : ∀ i < 38, 8 ≤'),
        ('(_wrapperCode : ∀ i < 39, 8 ≤', '(_wrapperCode : ∀ i < 39, 7 ≤'),
        ('(wb+48).toNat+172 ≤', '(wb+48).toNat+171 ≤'),
        ('(_heapCode : ∀ a ∈ [p+16,p+24],', '(_heapCode : ∀ a ∈ [p+16],'),
        ('∀ i < 392, 8 ≤', '∀ i < 391, 8 ≤'),
        ('∀ i < 392, 8 ≤', '∀ i < 392, 7 ≤'),
        ('(_keepWrapper : ∀ a ∈ [p+16,p+24],', '(_keepWrapper : ∀ a ∈ [p+16],'),
        ('(_keepWrapper : ∀ a ∈ [p+16,p+24], ∀ i < 39,', '(_keepWrapper : ∀ a ∈ [p+16,p+24], ∀ i < 38,'),
        ('(_countSeparate : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48],', '(_countSeparate : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24],'),
        ('(_resumeReads : (∀ j < 8,', '(_resumeReads : (∀ j < 7,'),
        ('8 ≤ (s.reg 4-24+BitVec.ofNat 64 j-s.reg 7)', '8 ≤ (s.reg 4-16+BitVec.ofNat 64 j-s.reg 7)'),
        ('(∀ a ∈ [s.reg 7,s.reg 7+8], ∀ j < 8,', '(∀ a ∈ [s.reg 7], ∀ j < 8,'),
        ('(∀ a ∈ [s.reg 7,s.reg 7+8,s.reg 7+16], ∀ j < 8,', '(∀ a ∈ [s.reg 7,s.reg 7+8], ∀ j < 8,'),
        ('out.reg 0 = ProcessorSlots.growthWanted s', 'out.reg 0 = s.reg 6'),
        ('out.reg 2 = s.reg 7', 'out.reg 2 = s.reg 7+8'),
        ('out.reg 4 = s.reg 4+8', 'out.reg 4 = s.reg 4+16'),
        ('out.rip = s.mem.word (s.reg 4) 8 0', 'out.rip = s.mem.word (s.reg 4) 4 0'),
        ('.write (s.reg 7) 8 [b]', '.write (s.reg 7) 8 [p]'),
        ('(s.reg 7+8) 8 [ProcessorSlots.growthWanted s]', '(s.reg 7+8) 8 [s.reg 6]'),
        ('.write (s.reg 7+16) 8 [s.reg 6]', '.write (s.reg 7+16) 8 [s.reg 6+1]'),
        ('(out.mem.word (s.reg 7+16) 8 0).toNat', '(out.mem.word (s.reg 7+8) 8 0).toNat'),
        ('(s.reg 6).toNat ≤ (out.reg 0).toNat', '(s.reg 6).toNat < (out.reg 0).toNat'),
        ('[126,131,136,139,144,148,153,156,19,23]', '[126,131,136,139,144,148,153,156,19]'),
        ('else [s.reg 4-8,s.reg 4-24,s.reg 4-16,s.reg 7+16,s.reg 4]', 'else [s.reg 4-8,s.reg 4-24,s.reg 4-16,s.reg 7+16]'),
        ('(_slotsCode : ∀ a ∈ [s.reg 4-64,p+16,p+24],', '(_slotsCode : ∀ a ∈ [p+16,p+24],'),
        ('(_slotsCode : ∀ a ∈ [s.reg 4-64,p+16,p+24], ∀ i < 177,', '(_slotsCode : ∀ a ∈ [s.reg 4-64,p+16,p+24], ∀ i < 176,'),
        ('(_resumeCode : ∀ a ∈ [s.reg 7,s.reg 7+8,s.reg 7+16],', '(_resumeCode : ∀ a ∈ [s.reg 7,s.reg 7+8],'),
        ('(_resumeCode : ∀ a ∈ [s.reg 7,s.reg 7+8,s.reg 7+16], ∀ i < 177,', '(_resumeCode : ∀ a ∈ [s.reg 7,s.reg 7+8,s.reg 7+16], ∀ i < 176,'),
    ])


def resize_wrapper_statement_mutations():
    """Protect the composed call, allocation and return at both model boundaries."""
    return [
        ('∀ (_empty :', '∀ (_fixed : s.reg 4 = 0) (_empty :'),
        ('(_empty : s.reg 2 = 0)', '(_empty : True)'),
        ('(_size : s.reg 8 = 8)', '(_size : s.reg 8 = 16)'),
        ('0 < (s.reg 1).toNat', '0 ≤ (s.reg 1).toNat'),
        ('≤ 128)', '≤ 129)'),
        ('(_align : (s.reg 9).toNat ≤ 16)', '(_align : (s.reg 9).toNat ≤ 32)'),
        ('(_stack : 8 ≤', '(_stack : 7 ≤'),
        ('< 2^63 ∧', '< 2^64 ∧'),
        ('(s.reg 15).toNat ≤', '(s.reg 14).toNat ≤'),
        ('(s.reg 4).toNat-8)', '(s.reg 4).toNat-7)'),
        ('let entered := entryOutput base s', 'let entered := s'),
        ('let m := entered.mem', 'let m := s.mem'),
        ('let hb := base+48-3872', 'let hb := base+47-3872'),
        ('let hb := base+48-3872', 'let hb := base+48-3864'),
        ('let t := entered.reg 14+(hb+268825280)', 'let t := entered.reg 15+(hb+268825280)'),
        ('let t := entered.reg 14+(hb+268825280)', 'let t := entered.reg 14+(hb+268825288)'),
        ('let h := m.word t 8 0', 'let h := m.word t 4 0'),
        ('(entered.reg 1).toNat*8', '(entered.reg 1).toNat*4'),
        ('+15) >>> 4', '+7) >>> 4'),
        ('+15) >>> 4', '+15) >>> 3'),
        ('let p := m.word (k*8+(h+32)) 8 0', 'let p := m.word (k*8+(h+24)) 8 0'),
        ('let b := m.word (p+16) 8 0', 'let b := m.word (p+8) 8 0'),
        ('let nxt := m.word b 8 0', 'let nxt := m.word b 4 0'),
        ('let used := m.word (p+24) 8 0', 'let used := m.word (p+16) 8 0'),
        ('(_loaded : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)', '(_loaded : True)'),
        ('(_resizeLoaded : ∀ i v, ProcessorResizeEnter.bs[i]? = some v → m (base+48+BitVec.ofNat 64 i) = v)', '(_resizeLoaded : True)'),
        ('(_heapLoaded : ∀ i v, ProcessorHeap.bs[i]? = some v → m (hb+BitVec.ofNat 64 i) = v)', '(_heapLoaded : True)'),
        ('(_pc : s.rip = base)', '(_pc : s.rip = base+1)'),
        ('(_local : h ≠ 0)', '(_local : True)'),
        ('(_page : p ≠ 0)', '(_page : True)'),
        ('(_block : b ≠ 0)', '(_block : True)'),
        ('(_ret : ∀ a ∈ [p+16,p+24],', '(_ret : ∀ a ∈ [p+16],'),
        ('(_ret : ∀ a ∈ [p+16,p+24], ∀ j < 8,', '(_ret : ∀ a ∈ [p+16,p+24], ∀ j < 7,'),
        ('(_keepReturn : ∀ a ∈ [p+16,p+24],', '(_keepReturn : ∀ a ∈ [p+16],'),
        ('(_keepReturn : ∀ a ∈ [p+16,p+24], ∀ j < 8,', '(_keepReturn : ∀ a ∈ [p+16,p+24], ∀ j < 7,'),
        ('Observer.standard', '[]'),
        ('out.reg 0 = b', 'out.reg 0 = p'),
        ('out.reg 2 = b', 'out.reg 2 = nxt'),
        ('out.reg 4 = s.reg 4+8', 'out.reg 4 = s.reg 4+16'),
        ('out.rip = s.mem.word (s.reg 4) 8 0', 'out.rip = s.mem.word (s.reg 4) 4 0'),
        ('(m.write (p+16) 8 [nxt])', '(m.write (p+16) 4 [nxt])'),
        ('.write (p+24) 8 [used+1]', '.write (p+24) 8 [used+2]'),
        ('(out.reg 6).toNat = (s.reg 1).toNat*8', '(out.reg 6).toNat = (s.reg 1).toNat*4'),
        ('[0,1,2,4,6,7,8,9,10,16,17,18,19]', '[0,1,2,4,6,7,8,9,10,14,16,17,18,19]'),
        ('e.size = 8 ∧ e.isStore = true ∧ e.addr = s.reg 4-16', 'e.size = 8 ∧ e.isStore = true ∧ e.addr = s.reg 4-8'),
        ('(e.size = 0 ∧ (e.rip-(base+48)).toNat < 172)', '(e.size = 8 ∧ (e.rip-(base+48)).toNat < 172)'),
        ('(e.rip-(base+48)).toNat < 172', '(e.rip-(base+48)).toNat < 171'),
        ('if e.isStore then e.addr ∈ [p+16,p+24]', 'if e.isStore then True'),
        ('else e.addr ∈ [t,k*8+(h+32),p+16,b,p+24,entered.reg 4]', 'else True'),
        ('(e.rip-hb).toNat < 392', '(e.rip-hb).toNat < 391'),
        ('e.size = 8 ∧ e.isStore = false ∧ e.addr = s.reg 4', 'e.size = 8 ∧ e.isStore = false ∧ e.addr = s.reg 4+8'),
    ]


def check_resize_wrapper_claims(lean, env):
    check_statement(lean, env, "ProcessorResizeOrAbortEnterClaims", [
        ('∀ (_loaded :', '∀ (_fixed : s.reg 4 = 0) (_loaded :'),
        ('(_loaded : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)', '(_loaded : True)'),
        ('(_pc : s.rip = base)', '(_pc : s.rip = base+1)'),
        ('(_stack : 8 ≤', '(_stack : 7 ≤'),
        ('< 2^63 ∧', '< 2^64 ∧'),
        ('(s.reg 15).toNat ≤', '(s.reg 14).toNat ≤'),
        ('(s.reg 4).toNat-8)', '(s.reg 4).toNat-7)'),
        ('(_code : ∀ i < 39, 8 ≤', '(_code : ∀ i < 38, 8 ≤'),
        ('(_code : ∀ i < 39, 8 ≤', '(_code : ∀ i < 39, 7 ≤'),
        ('(4,s.reg 4-16)', '(4,s.reg 4-8)'),
        ('(16,Op.eval', '(15,Op.eval'),
        ('(.borrow 64)', '(.borrow 32)'),
        ('(.ovfSub 64)', '(.ovfAdd 64)'),
        ('W.ofBool (s.reg 4-8-s.reg 15=0)', 'W.ofBool (s.reg 4-8-s.reg 15=1)'),
        ('W.ext (s.reg 4-8-s.reg 15) 63 1', 'W.ext (s.reg 4-8-s.reg 15) 31 1'),
        ('mem := s.mem.write (s.reg 4-16) 8 [base+18]', 'mem := s.mem.write (s.reg 4-8) 8 [base+18]'),
        ('mem := s.mem.write (s.reg 4-16) 8 [base+18]', 'mem := s.mem.write (s.reg 4-16) 4 [base+18]'),
        ('[base+18]', '[base+17]'),
        ('rip := base+48', 'rip := base+49'),
        ('Observer.standard', '[]'),
        ('e.size = 0 ∧ e.isStore = false', 'e.size = 0 ∧ True'),
        ('e.size = 8 ∧ e.isStore = true', 'e.size = 8 ∧ e.isStore = false'),
        ('e.size = 8 ∧ e.isStore = true', 'e.size = 4 ∧ e.isStore = true'),
        ('e.addr = s.reg 4-16', 'e.addr = s.reg 4-8'),
        ('(e.rip-base).toNat < 39', '(e.rip-base).toNat < 38'),
    ])
    check_statement(lean, env, "ProcessorResizeOrAbortResumeClaims", [
        ('∀ (_loaded :', '∀ (_fixed : s.reg 4 = 0) (_loaded :'),
        ('(_loaded : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)', '(_loaded : True)'),
        ('(_pc : s.rip = base+18)', '(_pc : s.rip = base+17)'),
        ('(_success : s.reg 0 = 0)', '(_success : s.reg 0 = 1)'),
        ('(_success : s.reg 0 = 0)', '(_success : True)'),
        ('(0,s.reg 2)', '(0,s.reg 1)'),
        ('(4,s.reg 4+16)', '(4,s.reg 4+8)'),
        ('(.carry 64) (s.reg 4) 8 0', '(.carry 64) (s.reg 4) 16 0'),
        ('(.ovfAdd 64)', '(.ovfAdd 32)'),
        ('W.ofBool (s.reg 4+8=0)', 'W.ofBool (s.reg 4+8=1)'),
        ('W.ext (s.reg 4+8) 63 1', 'W.ext (s.reg 4+8) 31 1'),
        ('(17,W.ofBool', '(20,W.ofBool'),
        ('mem := s.mem', 'mem := fun a => s.mem (a+1)'),
        ('rip := s.mem.word (s.reg 4+8) 8 0', 'rip := s.mem.word (s.reg 4) 8 0'),
        ('rip := s.mem.word (s.reg 4+8) 8 0', 'rip := s.mem.word (s.reg 4+8) 4 0'),
        ('Observer.standard', '[]'),
        ('e.size = 0 ∧ e.isStore = false', 'e.size = 0 ∧ True'),
        ('e.size = 8 ∧ e.isStore = false', 'e.size = 8 ∧ True'),
        ('e.size = 8 ∧ e.isStore = false', 'e.size = 4 ∧ e.isStore = false'),
        ('e.addr = s.reg 4+8', 'e.addr = s.reg 4+16'),
        ('(e.rip-base).toNat < 39', '(e.rip-base).toNat < 38'),
    ])
    check_statement(lean, env, "ProcessorResizeOrAbortAllocateClaims", resize_wrapper_statement_mutations() + [
        ('(_entryCode : ∀ i < 39, 8 ≤', '(_entryCode : ∀ i < 38, 8 ≤'),
        ('(_entryCode : ∀ i < 39, 8 ≤', '(_entryCode : ∀ i < 39, 7 ≤'),
        ('(base+48).toNat+172 ≤', '(base+48).toNat+171 ≤'),
        ('(_heapCode : ∀ a ∈ [p+16,p+24],', '(_heapCode : ∀ a ∈ [p+16],'),
        ('∀ i < 392, 8 ≤', '∀ i < 391, 8 ≤'),
        ('∀ i < 392, 8 ≤', '∀ i < 392, 7 ≤'),
        ('(_keepCode : ∀ a ∈ [p+16,p+24],', '(_keepCode : ∀ a ∈ [p+16],'),
        ('(_keepCode : ∀ a ∈ [p+16,p+24], ∀ i < 39,', '(_keepCode : ∀ a ∈ [p+16,p+24], ∀ i < 38,'),
    ])


def resize_heap_statement_mutations():
    """Protect the composed allocation result at both processor and Sail boundaries."""
    return [
        ('∀ (_empty :', '∀ (_fixed : s.reg 4 = 0) (_empty :'),
        ('(_empty : s.reg 2 = 0)', '(_empty : True)'),
        ('(_size : s.reg 8 = 8)', '(_size : s.reg 8 = 16)'),
        ('0 < (s.reg 1).toNat', '0 ≤ (s.reg 1).toNat'),
        ('≤ 128)', '≤ 129)'),
        ('(_align : (s.reg 9).toNat ≤ 16)', '(_align : (s.reg 9).toNat ≤ 32)'),
        ('let hb := base-3872', 'let hb := base-3864'),
        ('let bytes := BitVec.ofNat 64 ((s.reg 1).toNat*8)', 'let bytes := BitVec.ofNat 64 ((s.reg 1).toNat*4)'),
        ('let t := s.reg 14+(hb+268825280)', 'let t := s.reg 15+(hb+268825280)'),
        ('let t := s.reg 14+(hb+268825280)', 'let t := s.reg 14+(hb+268825288)'),
        ('let h := s.mem.word t 8 0', 'let h := s.mem.word t 4 0'),
        ('let k := (bytes+15) >>> 4', 'let k := (bytes+7) >>> 4'),
        ('let k := (bytes+15) >>> 4', 'let k := (bytes+15) >>> 3'),
        ('let p := s.mem.word (k*8+(h+32)) 8 0', 'let p := s.mem.word (k*8+(h+24)) 8 0'),
        ('let b := s.mem.word (p+16) 8 0', 'let b := s.mem.word (p+8) 8 0'),
        ('let nxt := s.mem.word b 8 0', 'let nxt := s.mem.word b 4 0'),
        ('let used := s.mem.word (p+24) 8 0', 'let used := s.mem.word (p+16) 8 0'),
        ('(_loaded : ∀ i v, ProcessorResizeEnter.bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)', '(_loaded : True)'),
        ('(_heapLoaded : ∀ i v, ProcessorHeap.bs[i]? = some v → s.mem (hb+BitVec.ofNat 64 i) = v)', '(_heapLoaded : True)'),
        ('(_pc : s.rip = base)', '(_pc : s.rip = base+1)'),
        ('(_local : h ≠ 0)', '(_local : True)'),
        ('(_page : p ≠ 0)', '(_page : True)'),
        ('(_block : b ≠ 0)', '(_block : True)'),
        ('(_ret : ∀ a ∈ [p+16,p+24],', '(_ret : ∀ a ∈ [p+16],'),
        ('(_ret : ∀ a ∈ [p+16,p+24], ∀ j < 8,', '(_ret : ∀ a ∈ [p+16,p+24], ∀ j < 7,'),
        ('Observer.standard', '[]'),
        ('out.reg 0 = 0', 'out.reg 0 = 1'),
        ('out.reg 2 = b', 'out.reg 2 = p'),
        ('out.reg 4 = s.reg 4+8', 'out.reg 4 = s.reg 4+16'),
        ('out.rip = s.mem.word (s.reg 4) 8 0', 'out.rip = s.mem.word (s.reg 4) 4 0'),
        ('(s.mem.write (p+16) 8 [nxt])', '(s.mem.write (p+16) 4 [nxt])'),
        ('.write (p+24) 8 [used+1]', '.write (p+24) 8 [used+2]'),
        ('(out.reg 6).toNat = (s.reg 1).toNat*8', '(out.reg 6).toNat = (s.reg 1).toNat*4'),
        ('[0,1,2,4,6,7,8,9,10,16,17,18,19]', '[0,1,2,4,6,7,8,9,10,14,16,17,18,19]'),
        ('(e.size = 0 ∧ (e.rip-base).toNat < 172)', '(e.size = 8 ∧ (e.rip-base).toNat < 172)'),
        ('(e.rip-base).toNat < 172', '(e.rip-base).toNat < 171'),
        ('e.isStore = false', 'True'),
        ('e.size = 8 ∧', 'e.size = 16 ∧'),
        ('then e.addr ∈ [p+16,p+24]', 'then True'),
        ('else e.addr ∈ [t,k*8+(h+32),p+16,b,p+24,s.reg 4]', 'else True'),
        ('(e.rip-hb).toNat < 392', '(e.rip-hb).toNat < 391'),
    ]


def heap_statement_mutations():
    """Shared expanded execution statement, also protected at the Sail boundary."""
    return [
        ('∀ (_loaded :', '∀ (_fixed : s.reg 4 = 0) (_loaded :'),
        ('(_loaded : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)', '(_loaded : True)'),
        ('(_pc : s.rip = base)', '(_pc : s.rip = base+1)'),
        ('0 < (s.reg 6).toNat', '0 ≤ (s.reg 6).toNat'),
        ('(s.reg 6).toNat ≤ 1024', '(s.reg 6).toNat ≤ 1025'),
        ('(s.reg 2).toNat ≤ 16', '(s.reg 2).toNat ≤ 32'),
        ('∧ h ≠ 0 ∧ p ≠ 0', '∧ True ∧ p ≠ 0'),
        ('∧ p ≠ 0 ∧ b ≠ 0', '∧ True ∧ b ≠ 0'),
        ('∧ b ≠ 0)', '∧ True)'),
        ('let t := s.reg 14+(base+268825280)', 'let t := s.reg 15+(base+268825280)'),
        ('let t := s.reg 14+(base+268825280)', 'let t := s.reg 14+(base+268825288)'),
        ('let h := s.mem.word t 8 0', 'let h := s.mem.word t 4 0'),
        ('let k := (s.reg 6+15) >>> 4', 'let k := (s.reg 6+7) >>> 4'),
        ('let k := (s.reg 6+15) >>> 4', 'let k := (s.reg 6+15) >>> 3'),
        ('let p := s.mem.word (k*8+(h+32)) 8 0', 'let p := s.mem.word (k*8+(h+24)) 8 0'),
        ('let b := s.mem.word (p+16) 8 0', 'let b := s.mem.word (p+8) 8 0'),
        ('let nxt := s.mem.word b 8 0', 'let nxt := s.mem.word b 4 0'),
        ('let used := s.mem.word (p+24) 8 0', 'let used := s.mem.word (p+16) 8 0'),
        ('[(0,0),(1,p),(2,b)', '[(0,1),(1,p),(2,b)'),
        ('(2,b),(4,s.reg 4+8)', '(2,p),(4,s.reg 4+8)'),
        ('(4,s.reg 4+8),(7,h)', '(4,s.reg 4+16),(7,h)'),
        ('(7,h),(8,k)', '(7,p),(8,k)'),
        ('(8,k),(9,s.reg 2)', '(8,k+1),(9,s.reg 2)'),
        ('(9,s.reg 2),(16,0)', '(9,s.reg 9),(16,0)'),
        ('(16,0),(17,1),(18,0),(19,0)', '(16,0),(17,0),(18,0),(19,0)'),
        ('(s.mem.write (p+16) 8 [nxt])', '(s.mem.write (p+16) 4 [nxt])'),
        ('.write (p+24) 8 [used+1]', '.write (p+24) 8 [used+2]'),
        ('rip := s.mem.word (s.reg 4) 8 0', 'rip := s.mem.word (s.reg 4) 4 0'),
        ('(_ret : ∀ a ∈ [p+16,p+24],', '(_ret : ∀ a ∈ [p+16],'),
        ('(_ret : ∀ a ∈ [p+16,p+24], ∀ j < 8,', '(_ret : ∀ a ∈ [p+16,p+24], ∀ j < 7,'),
        ('Observer.standard', '[]'),
        ('e.isStore = false', 'True'),
        ('e.size = 0', 'True'),
        ('e.size = 8', 'e.size = 16'),
        ('then e.addr ∈ [p+16,p+24]', 'then True'),
        ('(e.rip-base).toNat < 392', '(e.rip-base).toNat < 391'),
    ]


def check_heap_claims(lean, env, extended):
    check_statement(lean, env, "ProcessorResizeHeapClaims", resize_heap_statement_mutations() + [
        ('base.toNat + 172 ≤', 'base.toNat + 171 ≤'),
        ('(_code : ∀ a ∈ [p+16,p+24],', '(_code : ∀ a ∈ [p+16],'),
        ('∀ i < 392, 8 ≤', '∀ i < 391, 8 ≤'),
        ('∀ i < 392, 8 ≤', '∀ i < 392, 7 ≤'),
    ])
    check_statement(lean, env, "ProcessorHeapClaims", heap_statement_mutations() + [
        ('∀ i < 392, 8 ≤', '∀ i < 391, 8 ≤'),
        ('∀ i < 392, 8 ≤', '∀ i < 392, 7 ≤'),
    ])
    check_statement(lean, env, "ProcessorHeapBinClaims", [
        ('(_positive :', '(_fixed : s.reg 6 = 8) (_positive :'),
        ('0 < (s.reg 6).toNat', '0 ≤ (s.reg 6).toNat'),
        ('≤ 1024)', '≤ 1025)'),
        ('= ((s.reg 6).toNat+15)/16', '= ((s.reg 6).toNat+15)/32'),
        ('1 ≤', '0 ≤'),
        ('≤ 64 :=', '≤ 65 :='),
    ])
    check_statement(lean, env, "ProcessorHeapMetadataClaims", [
        ('(_count :', '(_fixed : base = 0) (_count :'),
        ('< 2^64-1', '≤ 2^64-1'),
        ('.reg 0 = 0', '.reg 0 = 1'),
        ('.reg 2 = block base s', '.reg 2 = page base s'),
        ('(page base s+16) 8 0', '(page base s+16) 4 0'),
        ('= nextBlock base s', '= block base s'),
        ('(page base s+24) 8 0', '(page base s+24) 4 0'),
        ('= (used base s).toNat+1', '= (used base s).toNat+2'),
    ])
    if extended:
        check_statement(lean, env, "ProcessorHeapExtendedCoverageClaims", [
            ('(392,99,.complete)', '(391,99,.complete)'),
            ('(392,99,.complete)', '(392,98,.complete)'),
            ('(392,99,.complete)', '(392,99,.decode)'),
        ])
    else:
        check_statement(lean, env, "ProcessorHeapCoverageClaims", [
            ('(348,89,.decode)', '(347,89,.decode)'),
            ('(348,89,.decode)', '(348,88,.decode)'),
            ('(348,89,.decode)', '(348,89,.complete)'),
        ])


def check_resize_claims(lean, env):
    check_statement(lean, env, "ProcessorResizeEnterClaims", [
        ('(_empty :', '(_fixedStack : s.reg 4 = 0) (_empty :'),
        ('(_empty : s.reg 2 = 0)', '(_empty : True)'),
        ('(_size : s.reg 8 = 8)', '(_size : s.reg 8 = 16)'),
        ('0 < (s.reg 1).toNat', '0 ≤ (s.reg 1).toNat'),
        ('(s.reg 1).toNat < 2^60', '(s.reg 1).toNat ≤ 2^60'),
        ('(s.reg 1).toNat < 2^60', '(s.reg 1).toNat < 2^61'),
        ('(_loaded : ∀ k b, bs[k]? = some b → s.mem (base + BitVec.ofNat 64 k) = b)', '(_loaded : True)'),
        ('s.rip = base)', 's.rip = base+1)'),
        ('(out.reg 6).toNat = (s.reg 1).toNat*8', '(out.reg 6).toNat = (s.reg 1).toNat*4'),
        ('out.reg 2 = s.reg 9', 'out.reg 2 = s.reg 8'),
        ('out.reg 7 = base-50992', 'out.reg 7 = base-50984'),
        ('out.rip = base-3872', 'out.rip = base-3864'),
        ('out.reg 4 = s.reg 4 ∧', 'out.reg 4 = s.reg 4+8 ∧'),
        ('out.mem = s.mem', 'True'),
        ('[0,1,2,6,7,10,16,17,18,19]', '[0,1,2,4,6,7,10,16,17,18,19]'),
        ('[0,1,2,6,7,10,16,17,18,19]', '[0,1,2,6,7,10,14,16,17,18,19]'),
        ('Observer.standard', '[]'),
        ('e.size = 0', 'e.size ≤ 8'),
        ('base.toNat + 172 ≤', 'base.toNat + 171 ≤'),
        ('(e.rip-base).toNat < 172', '(e.rip-base).toNat < 171'),
        ('(e.rip-base).toNat < 172', 'True'),
    ])
    check_statement(lean, env, "ProcessorResizeCoverageClaims", [
        ('(172,48,.complete)', '(171,48,.complete)'),
        ('(172,48,.complete)', '(172,47,.complete)'),
        ('(172,48,.complete)', '(172,48,.decode)'),
    ])
    check_statement(lean, env, "ProcessorResizeClaims", [
        ('(_invalid :', '(_fixed : base = 0) (_invalid :'),
        ('2^63 ≤ (s.reg 1).toNat ∨', '2^63 < (s.reg 1).toNat ∨'),
        ('(s.reg 1).toNat ∨ 2^63', '(s.reg 1).toNat ∧ 2^63'),
        ('2^63 ≤ (s.reg 1).toNat*', '2^62 ≤ (s.reg 1).toNat*'),
        ('(s.reg 1).toNat*(s.reg 8).toNat', '((s.reg 1)*(s.reg 8)).toNat'),
        ('(s.reg 8).toNat)', '(s.reg 9).toNat)'),
        ('(_loaded : ∀ k b, bs[k]? = some b → s.mem (base + BitVec.ofNat 64 k) = b)', '(_loaded : True)'),
        ('s.rip = base)', 's.rip = base+1)'),
        ('out.reg 0 = 1', 'out.reg 0 = 0'),
        ('out.reg 2 = 0', 'out.reg 2 = 1'),
        ('out.rip = s.mem.word (s.reg 4) 8 0', 'out.rip = s.mem.word (s.reg 4) 4 0'),
        ('out.reg 4 = s.reg 4+8', 'out.reg 4 = s.reg 4+16'),
        ('out.mem = s.mem', 'True'),
        ('[0,2,4,10,16,17,18,19]', '[0,1,2,4,10,16,17,18,19]'),
        ('[0,2,4,10,16,17,18,19]', '[0,2,4,8,10,16,17,18,19]'),
        ('Observer.standard', '[]'),
        ('e.isStore = false', 'True'),
        ('e.addr.toNat+e.size ≤', 'e.addr.toNat ≤'),
        ('base.toNat + 172 ≤', 'base.toNat + 171 ≤'),
        ('(_stackRoom : (s.reg 4).toNat + 8', '(_stackRoom : (s.reg 4).toNat + 7'),
        ('(e.rip-base).toNat < 172', '(e.rip-base).toNat < 171'),
        ('(e.rip-base).toNat < 172', 'True'),
        ('(∀ e ∈ es, e.size = 0 ∨', '(∀ e ∈ es, True ∨'),
    ])


def check_slots_stack_claims(lean, env):
    check_statement(lean, env, 'ProcessorSlotsStackClaims', [
        ('let small := entryOutput base s', 's.reg 4 = 0 → let small := entryOutput base s'),
        ('small.mem.word (small.reg 4) 8 0 = base+126', 'small.mem.word (small.reg 4) 8 0 = base+125'),
        ('small.mem.word (small.reg 4) 8 0', 'small.mem.word (small.reg 4+8) 8 0'),
        ('small.reg 4+24', 'small.reg 4+16'),
        ('small.reg 4+32', 'small.reg 4+24'),
        ('small.reg 4+40', 'small.reg 4+32'),
        ('small.reg 4+48', 'small.reg 4+40'),
        ('small.mem.word (small.reg 4+24) 8 0 = wanted s', 'small.mem.word (small.reg 4+24) 4 0 = wanted s'),
        ('small.mem.word (small.reg 4+32) 8 0 = s.reg 6', 'small.mem.word (small.reg 4+32) 8 0 = s.reg 7'),
        ('small.mem.word (small.reg 4+40) 8 0 = s.reg 7', 'small.mem.word (small.reg 4+40) 8 0 = s.reg 6'),
        ('small.mem.word (small.reg 4+48) 8 0 = s.mem.word (s.reg 4) 8 0', 'small.mem.word (small.reg 4+48) 8 0 = s.mem.word (s.reg 4+8) 8 0'),
        ('let grown := growthOutput base s', 's.reg 4 = 0 → let grown := growthOutput base s'),
        ('grown.mem.word (grown.reg 4) 8 0 = base+126', 'grown.mem.word (grown.reg 4) 8 0 = base+125'),
        ('grown.mem.word (grown.reg 4) 8 0', 'grown.mem.word (grown.reg 4+8) 8 0'),
        ('grown.reg 4+24', 'grown.reg 4+16'),
        ('grown.reg 4+32', 'grown.reg 4+24'),
        ('grown.reg 4+40', 'grown.reg 4+32'),
        ('grown.reg 4+48', 'grown.reg 4+40'),
        ('grown.mem.word (grown.reg 4+24) 8 0 = growthWanted s', 'grown.mem.word (grown.reg 4+24) 4 0 = growthWanted s'),
        ('grown.mem.word (grown.reg 4+32) 8 0 = s.reg 6', 'grown.mem.word (grown.reg 4+32) 8 0 = s.reg 7'),
        ('grown.mem.word (grown.reg 4+40) 8 0 = s.reg 7', 'grown.mem.word (grown.reg 4+40) 8 0 = s.reg 6'),
        ('grown.mem.word (grown.reg 4+48) 8 0 = s.mem.word (s.reg 4) 8 0', 'grown.mem.word (grown.reg 4+48) 8 0 = s.mem.word (s.reg 4+8) 8 0'),
    ])
    check_statement(lean, env, 'ProcessorSlotsCountClaims', [
        ('(_sep :', '(_fixed : base = 0) (_sep :'),
        ('[s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48]', '[s.reg 4-16,s.reg 4-8,s.reg 4-24]'),
        ('∀ j < 8,', '∀ j < 7,'),
        ('8 ≤ (s.reg 7+16+BitVec.ofNat 64 j-a)', '7 ≤ (s.reg 7+16+BitVec.ofNat 64 j-a)'),
        ('s.reg 7+16+BitVec.ofNat 64 j-a', 's.reg 7+8+BitVec.ofNat 64 j-a'),
        ('(growthOutput base s).mem.word', 's.mem.word'),
        ('= s.mem.word (s.reg 7+16) 8 0', '= s.mem.word (s.reg 7+8) 8 0'),
    ])
    check_statement(lean, env, 'ProcessorSlotsReturnedInputsClaims', [
        ('(_sep : CountSeparate s)', '(_sep : True)'),
        ('(_sep :', '(_fixed : s.reg 4 = 0) (_sep :'),
        ('(growthOutput base s).reg 4+8', '(growthOutput base s).reg 4+16'),
        ('[s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4,s.reg 7+16]', '[s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4]'),
        ('[s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4,s.reg 7+16]', '[s.reg 4-16,s.reg 4-8,s.reg 4,s.reg 7+16]'),
        ('returned.mem.word a 8 0', 'returned.mem.word a 4 0'),
        ('(growthOutput base s).mem.word a 8 0', 's.mem.word a 8 0'),
        ('returned.mem.word (returned.reg 4+32) 8 0 = s.reg 7', 'returned.mem.word (returned.reg 4+24) 8 0 = s.reg 7'),
        ('returned.mem.word (returned.reg 4+24) 8 0 = s.reg 6', 'returned.mem.word (returned.reg 4+16) 8 0 = s.reg 6'),
        ('returned.mem.word (returned.reg 4+16) 8 0 = growthWanted s', 'returned.mem.word (returned.reg 4+16) 8 0 = wanted s'),
        ('8 0+16) 8 0 = s.mem.word', '8 0+8) 8 0 = s.mem.word'),
        ('(returned.reg 4+40) 8 0', '(returned.reg 4+48) 8 0'),
        ('s.mem.word (s.reg 4) 8 0', 's.mem.word (s.reg 4) 4 0'),
    ])
    check_statement(lean, env, 'ProcessorSlotsReturnedGrowthClaims', [
        ('(_sumFits :', '(_fixed : s.reg 6 = 1) (_sumFits :'),
        ('< 2^64)', '≤ 2^64)'),
        ('(_sep : CountSeparate s)', '(_sep : True)'),
        ('(_saved : Saved base s returned)', '(_saved : True)'),
        ('(originalCount returned).toNat ≤', '(originalCount returned).toNat <'),
        ('(requested returned).toNat ≤', '(requested returned).toNat <'),
        ('(resizedCapacity returned).toNat-(originalCount returned).toNat', '(resizedCapacity returned).toNat+(originalCount returned).toNat'),
        ('(resumeOutput returned).mem.word (s.reg 7+16)', '(resumeOutput returned).mem.word (s.reg 7+8)'),
        ('8 0).toNat+(s.reg 6).toNat ∧', '8 0).toNat+(s.reg 7).toNat ∧'),
        ('8 0).toNat+(s.reg 6).toNat ≤', '8 0).toNat+(s.reg 6).toNat <'),
    ])
    check_statement(lean, env, 'ProcessorSlotsResumeSavedClaims', [
        ('(_sumFits :', '(_fixed : base = 0) (_sumFits :'),
        ('< 2^64)', '≤ 2^64)'),
        ('(_sep : CountSeparate s)', '(_sep : True)'),
        ('(_saved : Saved base s returned)', '(_saved : True)'),
        ('(_loaded : (ProcessorRun.image bs).In base returned.mem)', '(_loaded : True)'),
        ('returned.rip = base+126', 'returned.rip = base+125'),
        ('(_reads : ResumeSeparate returned)', '(_reads : True)'),
        ('(_code : ResumeCodeSeparate base returned)', '(_code : True)'),
        ('Observer.standard', '[]'),
        ('n u returned = some', 'n u s = some'),
        ('some (resumeOutput returned,es)', 'some (returned,es)'),
        ('∀ e ∈ es,', '∀ e ∈ ([] : List Event),'),
        ('ResumeAccess returned e ∧', 'True ∧'),
        ('ResumePC base e) ∧', 'True) ∧'),
        ('(resumeOutput returned).mem.word (s.reg 7+16)', '(resumeOutput returned).mem.word (s.reg 7+8)'),
        ('8 0).toNat+(s.reg 6).toNat ∧', '8 0).toNat+(s.reg 7).toNat ∧'),
        ('8 0).toNat+(s.reg 6).toNat ≤', '8 0).toNat+(s.reg 6).toNat <'),
        ('(resumeOutput returned).reg 4 = s.reg 4+8', '(resumeOutput returned).reg 4 = s.reg 4+16'),
        ('(resumeOutput returned).rip = s.mem.word (s.reg 4) 8 0', '(resumeOutput returned).rip = returned.mem.word (s.reg 4) 8 0'),
    ])


def check_slots_claims(lean, env):
    check_slots_stack_claims(lean, env)
    check_slots_enter_claims(lean, env)
    check_slots_resume_claims(lean, env)
    check_statement(lean, env, 'ProcessorSlotsClaims', [
        ('(_pc :', '(_fixed : base = 0) (_pc :'),
        ('(_loaded : (ProcessorRun.image bs).In base s.mem)', '(_loaded : True)'),
        ('s.rip = base)', 's.rip = base+1)'),
        ('(_room : (s.mem.word (s.reg 7+16) 8 0).toNat ≤ (s.mem.word (s.reg 7+8) 8 0).toNat ∧',
         '(_room : True ∧'),
        ('      (s.reg 6).toNat ≤', '      (s.reg 6).toNat <'),
        ('(_return : ∀ j < 8,', '(_return : ∀ j < 7,'),
        ('(_code : ∀ k < 177,', '(_code : ∀ k < 176,'),
        ('base+BitVec.ofNat 64 k-(s.reg 7+16)', 'base+BitVec.ofNat 64 k+(s.reg 7+16)'),
        ('(0,cap-old)', '(0,cap+old)'),
        ('(1,old)', '(1,cap)'),
        ('(2,cap)', '(2,old)'),
        ('(4,s.reg 4+8)', '(4,s.reg 4+16)'),
        ('(.carry 64)', '(.carry 32)'),
        ('(.ovfAdd 64)', '(.ovfSub 64)'),
        ('(17,W.ofBool (old+s.reg 6 = 0))', '(17,0)'),
        ('63 1)', '31 1)'),
        ('mem := s.mem.write (s.reg 7+16) 8', 'mem := s.mem.write (s.reg 7+8) 8'),
        ('8 [old+s.reg 6]', '4 [old+s.reg 6]'),
        ('[old+s.reg 6]', '[old-s.reg 6]'),
        ('rip := s.mem.word (s.reg 4) 8 0', 'rip := s.mem.word (s.reg 4) 4 0'),
        ('Observer.standard', '[]'),
        ('∀ e ∈ es,', '∀ e ∈ ([] : List Event),'),
        ('e.size = 0 ∧ e.isStore = false', 'e.size = 0 ∧ True'),
        ('e.size = 8 ∧', 'e.size = 4 ∧'),
        ('then e.addr = s.reg 7+16', 'then e.addr = s.reg 7+8'),
        ('[s.reg 7+16,s.reg 7+8,s.reg 4]', '[s.reg 7+16,s.reg 7+8]'),
        ('(e.rip-base).toNat < 24', '(e.rip-base).toNat < 177'),
    ])
    check_statement(lean, env, 'ProcessorSlotsGrowthClaims', [
        ('(_room :', '(_extra : s.reg 6 = 0) (_room :'),
        ('      (s.reg 6).toNat ≤', '      (s.reg 6).toNat <'),
        ('((output s).mem.word', '(s.mem.word'),
        ('((output s).mem.word (s.reg 7+16) 8 0)', '((output s).mem.word (s.reg 7+16) 4 0)'),
        ('((output s).mem.word (s.reg 7+16)', '((output s).mem.word (s.reg 7+8)'),
        ('8 0).toNat+(s.reg 6).toNat ∧', '8 0).toNat+(s.reg 2).toNat ∧'),
        ('8 0).toNat+(s.reg 6).toNat ≤', '8 0).toNat+(s.reg 6).toNat <'),
        ('≤ (s.mem.word (s.reg 7+8) 8 0).toNat :=', '≤ (s.mem.word (s.reg 7+16) 8 0).toNat :='),
    ])


def check_call_claims(lean, env):
    check_statement(lean, env, 'ProcessorCallStackClaims', [
        ('let out := entryState base s', 'let out := entryState (base+1) s'),
        ('let out := resumeState base s', 'let out := s'),
        ('(out.reg 4) 8 0', '(out.reg 4) 4 0'),
        ('= base+74 ∧', '= base+73 ∧'),
        ('(out.reg 4+8) 8 0 = s.reg 3', '(out.reg 4+8) 8 0 = s.reg 5'),
        ('(out.reg 4+16) 8 0', '(out.reg 4+24) 8 0'),
        ('8 0 = s.reg 4+296', '8 0 = s.reg 4+304'),
        ('(s.reg 4+296) 8 0 = s.mem.word', '(s.reg 4+288) 8 0 = s.mem.word'),
        ('(s.reg 4+304) 8 0 = s.mem.word', '(s.reg 4+300) 8 0 = s.mem.word'),
        ('(s.reg 4+312) 8 0 = s.mem.word', '(s.reg 4+316) 8 0 = s.mem.word'),
        ('s.mem.word (s.reg 4+56) 8 0', 's.mem.word (s.reg 4+48) 8 0'),
        ('s.mem.word (s.reg 4+64) 8 0', 'out.mem.word (s.reg 4+64) 8 0'),
        ('s.mem.word (s.reg 4+72) 8 0', 's.mem.word (s.reg 4+80) 8 0'),
        ('(s.reg 4+120) 8 0', '(s.reg 4+112) 8 0'),
        ('(s.reg 4+128) 8 0', '(s.reg 4+136) 8 0'),
        ('(s.reg 4+56) 8 0 = s.reg 7', '(s.reg 4+56) 8 0 = s.reg 6'),
        ('(s.reg 4+64) 8 0 = s.reg 8', '(s.reg 4+64) 4 0 = s.reg 8'),
        ('(s.reg 4+72) 8 0 = s.reg 9', '(s.reg 4+72) 8 1 = s.reg 9'),
    ])
    common = [
        ('(_pc :', '(_fixed : base = 0) (_pc :'),
        ('(_loaded : (ProcessorRun.image bs).In base s.mem)', '(_loaded : True)'),
        ('∀ k < 117, 8 ≤', '∀ k < 117, 7 ≤'),
        ('∀ k < 117,', '∀ k < 116,'),
        ('base+BitVec.ofNat 64 k-a', 'base+BitVec.ofNat 64 k+a'),
        ('Observer.standard', '[]'),
        ('mem := memory', 'mem := s.mem'),
        ('e.size = 0 ∧ e.isStore = false', 'e.size = 0 ∧ True'),
        ('e.size = 8 ∧', 'e.size = 4 ∧'),
        ('e.addr ∈ if e.isStore', 'e.addr ∈ if !e.isStore'),
        ('(e.rip-base).toNat < 117', '(e.rip-base).toNat < 116'),
        ('∀ e ∈ es,', '∀ e ∈ ([] : List Event),'),
    ]
    check_statement(lean, env, 'ProcessorCallEnterClaims', common + [
        ('s.rip = base)', 's.rip = base+1)'),
        ('(_separate : ∀ a ∈ [s.reg 4+296,s.reg 4+304,s.reg 4+312,s.reg 4,s.reg 4+8,s.reg 4-8]',
         '(_separate : ∀ a ∈ [s.reg 4+296,s.reg 4+304,s.reg 4+312,s.reg 4,s.reg 4+8]'),
        ('(sp+296) 8 [s.mem.word', '(sp+288) 8 [s.mem.word'),
        ('(sp+304) 8', '(sp+300) 8'),
        ('(sp+312) 8', '(sp+316) 8'),
        ('(sp+56) 8 0', '(sp+48) 8 0'),
        ('(sp+64) 8 0', '(sp+64) 4 0'),
        ('(sp+72) 8 0', '(sp+80) 8 0'),
        ('(sp+0) 8 [s.reg 3]', '(sp+0) 8 [s.reg 5]'),
        ('(sp+8) 8 [sp+296]', '(sp+8) 8 [sp+304]'),
        ('(sp-8) 8 [base+74]', '(sp-16) 8 [base+74]'),
        ('[base+74]', '[base+73]'),
        ('(0,s.reg 4+296)', '(0,s.reg 4+304)'),
        ('(2,s.reg 7)', '(2,s.reg 2)'),
        ('(4,s.reg 4-8)', '(4,s.reg 4)'),
        ('(s.reg 4+24) 8 0', '(s.reg 4+32) 8 0'),
        ('(s.reg 4+16) 8 0', '(s.reg 4+8) 8 0'),
        ('(11,s.mem.word', '(10,s.mem.word'),
        ('base+(-34980)', 'base+(-34979)'),
        ('else [s.reg 4+56,s.reg 4+64,s.reg 4+72,s.reg 4+24,s.reg 4+16]',
         'else [s.reg 4+56,s.reg 4+64,s.reg 4+72,s.reg 4+24]'),
    ])
    check_statement(lean, env, 'ProcessorCallResumeClaims', common + [
        ('s.rip = base+74', 's.rip = base+73'),
        ('(_separate : ∀ a ∈ [s.reg 4+120,s.reg 4+128,s.reg 4+56,s.reg 4+64,s.reg 4+72]',
         '(_separate : ∀ a ∈ [s.reg 4+120,s.reg 4+128,s.reg 4+56,s.reg 4+64]'),
        ('(sp+120) 8 [s.reg 2]', '(sp+120) 8 [s.reg 1]'),
        ('(sp+128) 8 [s.reg 6]', '(sp+128) 8 [s.reg 7]'),
        ('(sp+56) 8 [s.reg 7]', '(sp+56) 8 [s.reg 6]'),
        ('(sp+64) 8 [s.reg 8]', '(sp+64) 4 [s.reg 8]'),
        ('(sp+72) 8 [s.reg 9]', '(sp+80) 8 [s.reg 9]'),
        ('(5,s.reg 1)', '(5,s.reg 0)'),
        ('(1,s.reg 0)', '(1,s.reg 1)'),
        ('(.borrow 32)', '(.borrow 64)'),
        ('(.ovfSub 32)', '(.ovfSub 64)'),
        ('(16,Op.eval', '(15,Op.eval'),
        ('(19,Op.eval', '(20,Op.eval'),
        ('(17,W.ofBool', '(17,1+W.ofBool'),
        ('31 1)', '63 1)'),
        ('% 2^32 = 1', '= 1'),
        ('then base+117 else base+279', 'then base+279 else base+117'),
        ('else ([] : List W)', 'else [s.reg 4]'),
    ])


def copy_loop_statement_mutations():
    return [
        ('(_pc : s.rip = base+408)', '(_pc : s.rip = base+409)'),
        ('(_positive : 0 < n)', '(_positive : 1 < n)'),
        ('(_bound : (s.reg 0).toNat+64*n < 2^64)', '(_bound : (s.reg 0).toNat+64*n ≤ 2^64)'),
        ('64*(n-1) < (s.reg 2).toNat', '64*n < (s.reg 2).toNat'),
        ('(_stop : (s.reg 2).toNat ≤', '(_stop : (s.reg 2).toNat <'),
        ('(_apart : ∀ j < 64*n,', '(_apart : ∀ j < 64*n-1,'),
        ('64*n ≤ (s.reg 0+s.reg 3+BitVec.ofNat 64 j-', '32*n ≤ (s.reg 0+s.reg 3+BitVec.ofNat 64 j-'),
        ('(_image :', '(_fixed : base = 0) (_image :'),
        ('bs[i]?', 'bs[i+1]?'),
        ('e.size = 0 ∧ e.isStore = false', 'e.size = 0'),
        ('e.size = 32 ∧', 'e.size = 16 ∧'),
        ('if e.isStore then s.reg 1 else s.reg 3', 'if e.isStore then s.reg 3 else s.reg 1'),
        (').toNat+32 ≤ 64*n)', ').toNat ≤ 64*n)'),
        ('Observer.standard', '[]'),
        ('out = iterate base n s', 'out = iterate base (n+1) s'),
        ('out.rip = base+439', 'out.rip = base+408'),
        ('out.reg 0 = s.reg 0+BitVec.ofNat 64 (64*n)', 'out.reg 0 = s.reg 0+BitVec.ofNat 64 (32*n)'),
        ('l ∉ [0,16,17,18,19]', 'l ∉ [0,16,17,19]'),
        ('(List.range 8).map (Loc.v 0)', '(List.range 4).map (Loc.v 0)'),
        ('(List.range 8).map (Loc.v 1)', '(List.range 4).map (Loc.v 1)'),
        ('out.reg l = s.reg l', 'out.reg l = 0'),
        ('< 64*n then', '≤ 64*n then'),
        ('s.mem (s.reg 0+s.reg 3+(a-(s.reg 0+s.reg 1)))', 'out.mem (s.reg 0+s.reg 3+(a-(s.reg 0+s.reg 1)))'),
        ('else s.mem a', 'else 0'),
    ]


def copy_loop_code_mutations():
    return [
        ('(_code : ∀ i < 518,', '(_code : ∀ i < 517,'),
        ('64*n ≤ (base+BitVec.ofNat 64 i-', '32*n ≤ (base+BitVec.ofNat 64 i-'),
    ]


def check_copy_loop_claims(lean, env):
    check_statement(lean, env, 'ProcessorCopyLoopClaims',
                    copy_loop_statement_mutations() + copy_loop_code_mutations() + [
        ('some (out,es)', 'some (s,es)'),
        ('(e.rip-base).toNat < 518', '(e.rip-base).toNat < 517'),
        ('footprint e ∧', 'True ∧'),
    ])
    check_statement(lean, env, 'ProcessorCopyLoopMemoryClaims', [
        ('(_small : 64*n < 2^64)', '(_small : 64*n ≤ 2^64)'),
        ('(_apart : ∀ j < 64*n,', '(_apart : ∀ j < 64*n-1,'),
        ('64*n ≤ (s.reg 0+s.reg 3+BitVec.ofNat 64 j-', '32*n ≤ (s.reg 0+s.reg 3+BitVec.ofNat 64 j-'),
        ('iterate base n s', 'iterate base (n+1) s'),
        ('< 64*n then', '≤ 64*n then'),
        ('s.mem (s.reg 0+s.reg 3+', 's.mem (s.reg 0+s.reg 1+'),
        ('else s.mem a', 'else 0'),
        ('(_small :', '(_positive : 0 < n) (_small :'),
    ])
    lanes = []
    for r in (0, 1):
        for k in range(8):
            value = (f's.mem.word (s.reg 0+s.reg 3{ "+32" if r == 0 else ""}) 32 {k}'
                     if k < 4 else '0')
            lanes.append((f'(Loc.v {r} {k},{value})', f'(Loc.v {r} {k},1)'))
    check_statement(lean, env, 'ProcessorCopyLoopRegistersClaims', lanes + [
        ('let x := s.reg 0+64', 'let x := s.reg 0+32'),
        ('(0,x)', '(1,x)'),
        ('(16,Op.eval', '(15,Op.eval'),
        ('(.borrow 64)', '(.borrow 32)'),
        ('(19,Op.eval', '(20,Op.eval'),
        ('(.ovfSub 64)', '(.ovfSub 32)'),
        ('(17,W.ofBool (x-s.reg 2=0))', '(17,W.ofBool (x-s.reg 2=1))'),
        ('(18,W.ext (x-s.reg 2) 63 1)', '(18,W.ext (x-s.reg 2) 31 1)'),
    ])
    check_statement(lean, env, 'ProcessorCopyLoopIterationClaims', [
        ('iterate base 0 s = s', 'iterate base 1 s = s'),
        ('iterate base (n+1) s', 'iterate base (n+2) s'),
        ('iterate base n (pair base s)', 'iterate base n s'),
        ('(s.reg 0+64).toNat <', '(s.reg 0+32).toNat <'),
        ('< (s.reg 2).toNat', '≤ (s.reg 2).toNat'),
        ('then base+408 else base+439', 'then base+439 else base+408'),
        ('s.mem.write (s.reg 0+s.reg 1) 32', 's.mem.write (s.reg 0+s.reg 1) 16'),
        (').write (s.reg 0+s.reg 1+32) 32', ').write (s.reg 0+s.reg 1+16) 32'),
        ('s.mem.word (s.reg 0+s.reg 3) 32 0', 's.mem.word (s.reg 0+s.reg 3) 32 1'),
        ('s.mem.word (s.reg 0+s.reg 3+32) 32 3', 's.mem.word (s.reg 0+s.reg 3+32) 32 2'),
    ])


def copy_wide_statement_mutations():
    return [('(_pc : s.rip = base+361)', '(_pc : s.rip = base+362)'),
 ('(_large : 128 < (s.reg 0).toNat)', '(_large : 128 ≤ (s.reg 0).toNat)'),
 ('(_apart : ∀ j < (s.reg 0).toNat,', '(_apart : ∀ j < (s.reg 0).toNat-1,'),
 ('(s.reg 0).toNat ≤ (s.reg 3+BitVec.ofNat 64 j-', '(s.reg 0).toNat-1 ≤ (s.reg 3+BitVec.ofNat 64 j-'),
 ('(_image :', '(_bounded : (s.reg 0).toNat ≤ 4096) (_image :'),
 ('bs[i]?', 'bs[i+1]?'),
 ('(s.reg 0).toNat-1-(64-', '(s.reg 0).toNat-(64-'),
 ('(64-(s.reg 1).toNat%32)', '(32-(s.reg 1).toNat%32)'),
 ('(s.reg 1).toNat%32', '(s.reg 1).toNat%16'),
 ('%32))/64)', '%32))/32)'),
 ('e.size = 0 ∧ e.isStore = false', 'e.size = 0'),
 ('e.size = 32 ∧', 'e.size = 16 ∧'),
 ('if e.isStore then s.reg 1 else s.reg 3', 'if e.isStore then s.reg 3 else s.reg 1'),
 (').toNat+32 ≤ (s.reg 0).toNat)', ').toNat ≤ (s.reg 0).toNat)'),
 ('Observer.standard', '[]'),
 ('out = copied', 'out = s'),
 ('out.rip = base+300', 'out.rip = base+301'),
 ('out.reg 4 = s.reg 4', 'out.reg 4 = s.reg 4+8'),
 ('< (s.reg 0).toNat then', '≤ (s.reg 0).toNat then'),
 ('s.mem (s.reg 3+(a-s.reg 1))', 'out.mem (s.reg 3+(a-s.reg 1))'),
 ('else s.mem a', 'else 0')]


def copy_wide_code_mutations():
    return [('(_code : ∀ i < 518,', '(_code : ∀ i < 517,'),
 ('(s.reg 0).toNat ≤ (base+BitVec.ofNat 64 i-', '(s.reg 0).toNat-1 ≤ (base+BitVec.ofNat 64 i-')]


def check_copy_wide_claims(lean, env):
    check_statement(lean, env, 'ProcessorCopyWideClaims', copy_wide_statement_mutations() + copy_wide_code_mutations() + [('some (out,es)', 'some (s,es)'),
 ('(e.rip-base).toNat < 518', '(e.rip-base).toNat < 517'),
 ('footprint e ∧', 'True ∧')])
    check_statement(lean, env, 'ProcessorCopyWideAlignmentClaims', [('W.ext (s.reg 1) 0 32', 'W.ext (s.reg 3) 0 32'),
 ('&&& 31) 0 32', '&&& 15) 0 32'),
 ('&&& 31) 0 32', '&&& 31) 0 16'),
 ('let x := 64-q', 'let x := 32-q'),
 ('(7,q)', '(6,q)'),
 ('(0,x)', '(1,x)'),
 ('(16,Op.eval', '(15,Op.eval'),
 ('(.borrow 64) 64 q 0', '(.borrow 32) 64 q 0'),
 ('(19,Op.eval', '(20,Op.eval'),
 ('(.ovfSub 64) 64 q 0', '(.ovfSub 32) 64 q 0'),
 ('(17,W.ofBool (x=0))', '(17,W.ofBool (x=1))'),
 ('(18,W.ext x 63 1)', '(18,W.ext x 31 1)'),
 ('mem := s.mem', 'mem := fun _ => 0'),
 ('rip := base+408', 'rip := base+407')])
    check_statement(lean, env, 'ProcessorCopyWideCountClaims', [('reg 0).toNat = 64-', 'reg 0).toNat = 32-'),
 ('reg 0).toNat = 64-(s.reg 1).toNat%32', 'reg 0).toNat = 64-(s.reg 1).toNat%16'),
 ('let off := 64-', 'let off := 32-'),
 ('let n := ((s.reg 0).toNat-1-off)/64', 'let n := ((s.reg 0).toNat-off)/64'),
 ('-1-off)/64', '-1-off)/32'),
 ('(_large : 128 <', '(_large : 128 ≤'),
 ('0 < n ∧', '1 < n ∧'),
 ('off+64*n < (s.reg 0).toNat', 'off+64*n ≤ (s.reg 0).toNat'),
 ('off+64*(n-1) <', 'off+64*n <'),
 ('(s.reg 0).toNat-64 ≤ off+64*n', '(s.reg 0).toNat-64 < off+64*n')])


def copy_wide_body_statement_mutations():
    return [('(_image : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)', '(_image : True)'),
 ('(_pc : s.rip = base+131)', '(_pc : s.rip = base+132)'),
 ('(_stack : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152],',
  '(_stack : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144],'),
 ('∀ j < 8, (s.reg 0).toNat ≤', '∀ j < 7, (s.reg 0).toNat ≤'),
 ('(a+BitVec.ofNat 64 j-s.reg 1).toNat)', '(a+BitVec.ofNat 64 j-s.reg 3).toNat)'),
 ('out = ProcessorCopyReturn.output copied ∧', 'out = copied ∧'),
 ('out.reg 4 = s.reg 4+160', 'out.reg 4 = s.reg 4+152'),
 ('out.rip = s.mem.word (s.reg 4+152) 8 0', 'out.rip = s.mem.word (s.reg 4+144) 8 0'),
 ('out.reg 0 = s.mem.word (s.reg 4+32) 8 0', 'out.reg 0 = s.mem.word (s.reg 4+32) 4 0'),
 ('out.reg 2 = s.mem.word (s.reg 4+40) 8 0', 'out.reg 2 = s.mem.word (s.reg 4+32) 8 0'),
 ('out.reg 1 = s.mem.word (s.reg 4+48) 8 0', 'out.reg 1 = s.mem.word (s.reg 4+40) 8 0'),
 ('out.reg 5 = s.mem.word (s.reg 4+136) 8 0', 'out.reg 5 = s.mem.word (s.reg 4+144) 8 0'),
 ('out.reg 3 = s.mem.word (s.reg 4+144) 8 0', 'out.reg 3 = s.mem.word (s.reg 4+136) 8 0'),
 ('if (a-s.reg 1).toNat < (s.reg 0).toNat then', 'if (a-s.reg 1).toNat ≤ (s.reg 0).toNat then'),
 ('s.mem (s.reg 3+(a-s.reg 1)) else s.mem a', 's.mem (s.reg 3+(a-s.reg 1)+1) else s.mem a'),
 ('s.mem (s.reg 3+(a-s.reg 1)) else s.mem a', 's.mem (s.reg 3+(a-s.reg 1)) else 0'),
 ('e.size = 0 ∧ e.isStore = false', 'e.size = 0 ∧ True'),
 ('if e.isStore then s.reg 1 else s.reg 3', 'if e.isStore then s.reg 3 else s.reg 1'),
 ('e.isStore = false ∧ (e.size = 0', 'True ∧ (e.size = 0'),
 ('e.size = 0 ∨ e.size = 8', 'e.size = 0 ∨ e.size = 4'),
 ('e.addr ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152]',
  'e.addr ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144]'),
 ('Observer.standard', '[]'),
 ('(_large : 128 < (s.reg 0).toNat)', '(_large : 128 ≤ (s.reg 0).toNat)'),
 ('(_apart : ∀ j < (s.reg 0).toNat,', '(_apart : ∀ j < (s.reg 0).toNat-1,'),
 ('(s.reg 0).toNat ≤ (s.reg 3+BitVec.ofNat 64 j-', '(s.reg 0).toNat-1 ≤ (s.reg 3+BitVec.ofNat 64 j-'),
 ('(_image :', '(_fixed : base = 0) (_image :'),
 ('ProcessorCopyWide.output base chosen', 'ProcessorCopyLarge.output base chosen'),
 ('e.size = 32 ∧', 'e.size = 16 ∧'),
 ('.toNat+32 ≤ (s.reg 0).toNat)', '.toNat ≤ (s.reg 0).toNat)')]


def check_copy_wide_body_claims(lean, env):
    check_statement(lean, env, "ProcessorCopyWideBodyClaims", copy_wide_body_statement_mutations() + [('(_code : ∀ i < 518,', '(_code : ∀ i < 517,'),
 ('(_code : ∀ i < 518, (s.reg 0).toNat ≤', '(_code : ∀ i < 518, (s.reg 0).toNat-1 ≤'),
 ('(base+BitVec.ofNat 64 i-s.reg 1).toNat)', '(base+BitVec.ofNat 64 i-s.reg 3).toNat)'),
 ('some (out,es)', 'some (s,es)'),
 ('∀ e ∈ es, footprint e', '∀ e ∈ es, True'),
 ('∧ (e.rip-base).toNat < 518', '∧ (e.rip-base).toNat < 517')])


def clone_wide_statement_mutations():
    # The short path's size bounds are replaced by the loop branch condition.
    bounds = {"(_lo : 1 ≤", "(_hi : (s.reg 2).toNat ≤ 16)"}
    common = [(a, b) for a, b in clone_within_statement_mutations() if a not in bounds]
    return common + [('(_large : 16 < (s.reg 2).toNat)', '(_large : 16 ≤ (s.reg 2).toNat)'),
 ('(_apart : ∀ j < size,', '(_apart : ∀ j < size-1,'),
 ('size ≤ (s.reg 6+BitVec.ofNat 64 j-dst)', 'size-1 ≤ (s.reg 6+BitVec.ofNat 64 j-dst)')]


def clone_size_mutations():
    return [('(_fits : (s.reg 2).toNat < 2^61)', '(_fits : (s.reg 2).toNat ≤ 2^61)')]


def check_clone_wide_claims(lean, env):
    check_statement(lean, env, "ProcessorCloneWideClaims", clone_wide_statement_mutations() + clone_size_mutations() + [('(_stack : 160 ≤', '(_stack : 152 ≤'),
 ('(s.reg 4).toNat < 2^63', '(s.reg 4).toNat < 2^64'),
 ('(s.reg 15).toNat ≤ (s.reg 4).toNat-152', '(s.reg 15).toNat ≤ (s.reg 4).toNat-144'),
 ('∀ i < 518, 8 ≤', '∀ i < 517, 8 ≤'),
 ('∀ i < 518, 8 ≤', '∀ i < 518, 7 ≤'),
 ('∀ i < 177, 8 ≤', '∀ i < 176, 8 ≤'),
 ('∀ i < 177, 8 ≤', '∀ i < 177, 7 ≤'),
 ('(_copyCode : ∀ i < 518,', '(_copyCode : ∀ i < 517,'),
 ('size ≤ (base+BitVec.ofNat 64 i-dst)', 'size-1 ≤ (base+BitVec.ofNat 64 i-dst)'),
 ('some (out,es)', 'some (s,es)'),
 ('footprint e ∧', 'True ∧'),
 ('ProcessorCopyWideBody.Outcome base (ProcessorCloneResume.output base (ProcessorCloneReserve.output base '
  's) v) out ∧',
  'True ∧')])
    check_statement(lean, env, "ProcessorCloneCountClaims", [('< 2^61', '≤ 2^61'),
 ('s.reg 2 <<< (3 : Nat)', 's.reg 2 <<< (2 : Nat)'),
 ('(s.reg 2).toNat*8', '(s.reg 2).toNat*4'),
 ('(_fits :', '(_positive : 0 < (s.reg 2).toNat) (_fits :')])


def clone_capacity_statement_mutations():
    # Cover all size branches, retaining overlap support for short copies.
    common = []
    for a, b in clone_wide_statement_mutations():
        if a == "(_large : 16 < (s.reg 2).toNat)":
            continue
        if a == "(_apart : ∀ j < size,":
            a = "(_apart : 16 < (s.reg 2).toNat → ∀ j < size,"
            b = "(_apart : 16 < (s.reg 2).toNat → ∀ j < size-1,"
        common.append((a, b))
    return common + [('(_apart : 16 < (s.reg 2).toNat →', '(_apart : 15 < (s.reg 2).toNat →'),
 ('(_source :', '(_positive : 0 < (s.reg 2).toNat) (_source :')]


def check_clone_capacity_claims(lean, env):
    check_statement(lean, env, "ProcessorCloneCapacityClaims", clone_capacity_statement_mutations() +
                    clone_size_mutations() + clone_within_code_mutations() + [('some (out,es)', 'some (s,es)'),
 ('footprint e ∧', 'True ∧'),
 ('if s.reg 2 = 0 then', 'if s.reg 2 = 1 then'),
 ('≤ 16 then ProcessorCopyReturn.output', '≤ 17 then ProcessorCopyReturn.output'),
 ('then ProcessorCloneZero.exactOutput base s', 'then s'),
 ('ProcessorCopyWideBody.copied base', 'ProcessorCopyBody.copied base')])


def check_allocation_memory_claims(lean, env):
    check_statement(lean, env, "ProcessorRunMemoryClaims", [
        ("runM fetch o n u s = some", "runM fetch o (n+1) u s = some"),
        ("runM fetch o n u s = some", "runM X86.fetch o n u s = some"),
        ("runM fetch o n u s = some", "runM fetch Observer.standard n u s = some"),
        ("runM fetch o n u s = some", "runM fetch o n u out = some"),
        ("some (out,es)", "some (out,[])"),
        ("∀ (a : W),", "∀ (a : W), a = 0 →"),
        ("∀ e ∈ es,", "∀ e ∈ es.tail,"),
        ("e.isStore = true →", "e.isStore = false →"),
        ("e.size ≤", "e.size-1 ≤"),
        ("(a-e.addr).toNat", "(a+e.addr).toNat"),
        ("out.mem a = s.mem a", "s.mem a = s.mem a"),
        ("out.mem a = s.mem a", "out.mem (a+1) = s.mem a"),
    ])
    check_statement(lean, env, "ProcessorSlotsAllocateMemoryClaims", [
        ("(s.reg 7) 8 [ProcessorSlotsAllocate.block base s]", "(s.reg 7) 4 [ProcessorSlotsAllocate.block base s]"),
        ("(s.reg 7+8) 8 [ProcessorSlots.growthWanted s]", "(s.reg 7+16) 8 [ProcessorSlots.growthWanted s]"),
        ("(s.reg 7+16) 8 [s.reg 6]", "(s.reg 7+16) 8 [s.reg 2]"),
        ("m.word (s.reg 7) 8 0", "m.word (s.reg 7) 4 0"),
        ("m.word (s.reg 7+8) 8 0", "m.word (s.reg 7+16) 8 0"),
        ("m.word (s.reg 7+16) 8 0", "m.word (s.reg 7+8) 8 0"),
        ("8 0 = s.reg 6", "8 0 = s.reg 2"),
        ("example : ∀ (base : W) (s : State),", "example : ∀ (base : W) (s : State), s.reg 7 = 0 →"),
    ])


def clone_allocate_statement_mutations():
    """Protect entry, real allocation, copy, frame effects and original-source bytes."""
    return [('∀ (_image :', '∀ (_fixed : base = 0) (_image :'),
 ('(_image : ∀ i v, ProcessorCopy.bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)', '(_image : True)'),
 ('(_pc : s.rip = base)', '(_pc : s.rip = base+1)'),
 ('224 ≤ (s.reg 4).toNat', '216 ≤ (s.reg 4).toNat'),
 ('(s.reg 4).toNat < 2^63', '(s.reg 4).toNat < 2^64'),
 ('(s.reg 15).toNat ≤ (s.reg 4).toNat-216', '(s.reg 15).toNat ≤ (s.reg 4).toNat-208'),
 ('(_descriptor : ∀ a ∈ [s.reg 4-8,s.reg 4-16,s.reg 4-24],', '(_descriptor : ∀ a ∈ [s.reg 4-8,s.reg 4-16],'),
 ('∀ off ∈ [0,8,16], ∀ j < 8,', '∀ off ∈ [0,8,16], ∀ j < 7,'),
 ('(_slots : ∀ i v, ProcessorSlots.bs[i]? = some v → s.mem (sb+BitVec.ofNat 64 i) = v)', '(_slots : True)'),
 ('(_slotsCode : ∀ a ∈ initialStores, ∀ i < 177,', '(_slotsCode : ∀ a ∈ initialStores, ∀ i < 176,'),
 ('(_empty : s.mem.word (s.reg 7+16) 8 0 = 0 ∧ s.mem.word (s.reg 7+8) 8 0 = 0)', '(_empty : True)'),
 ('s.mem.word (s.reg 7+16) 8 0 = 0', 's.mem.word (s.reg 7+16) 8 0 = 1'),
 ('s.mem.word (s.reg 7+8) 8 0 = 0', 's.mem.word (s.reg 7+8) 8 0 = 1'),
 ('(_positive : 0 < (s.reg 2).toNat)', '(_positive : 0 ≤ (s.reg 2).toNat)'),
 ('(_small : (s.reg 2).toNat ≤ 128)', '(_small : (s.reg 2).toNat ≤ 129)'),
 ('let slot := ProcessorCloneEnter.output base s', 'let slot := ProcessorCloneEnter.output (base+1) s'),
 ('let sb := base+992', 'let sb := base+991'),
 ('let wb := sb-21808', 'let wb := sb-21800'),
 ('let hb := wb+48-3872', 'let hb := wb+48-3864'),
 ('let entered := ProcessorSlots.growthOutput sb slot',
  'let entered := ProcessorSlots.growthOutput (sb+1) slot'),
 ('let inner := ProcessorResizeOrAbort.entryOutput wb entered',
  'let inner := ProcessorResizeOrAbort.entryOutput (wb+1) entered'),
 ('let t := inner.reg 14+(hb+268825280)', 'let t := inner.reg 15+(hb+268825280)'),
 ('let h := m.word t 8 0', 'let h := m.word t 4 0'),
 ('let k := (BitVec.ofNat 64 ((inner.reg 1).toNat*8)+15) >>> 4',
  'let k := (BitVec.ofNat 64 ((inner.reg 1).toNat*4)+15) >>> 4'),
 ('let p := m.word (k*8+(h+32)) 8 0', 'let p := m.word (k*8+(h+24)) 8 0'),
 ('let b := m.word (p+16) 8 0', 'let b := m.word (p+8) 8 0'),
 ('let nxt := m.word b 8 0', 'let nxt := m.word b 4 0'),
 ('let used := m.word (p+24) 8 0', 'let used := m.word (p+16) 8 0'),
 ('let cap := ProcessorSlots.growthWanted slot', 'let cap := ProcessorSlots.growthWanted s'),
 ('let size := (s.reg 2).toNat*8', 'let size := (s.reg 2).toNat*4'),
 ('slot.reg 4-24,slot.reg 4-48,slot.reg 4-64,', 'slot.reg 4-24,slot.reg 4-48,'),
 ('slot.reg 4-16,slot.reg 4-8,slot.reg 4]', 'slot.reg 4-16,slot.reg 4-8]'),
 ('(m.write (p+16) 8 [nxt])', '(m.write (p+16) 4 [nxt])'),
 ('(p+24) 8 [used+1]', '(p+24) 8 [used]'),
 ('(slot.reg 7) 8 [b]', '(slot.reg 7) 8 [p]'),
 ('(slot.reg 7+8) 8 [cap]', '(slot.reg 7+8) 8 [slot.reg 6]'),
 ('(slot.reg 7+16) 8 [slot.reg 6]', '(slot.reg 7+16) 8 [0]'),
 ('let footprint : Event → Prop := fun e => e.size = 0 ∨', 'let footprint : Event → Prop := fun e => True ∨'),
 ('e.size = 8 ∧ e.addr ∈ if e.isStore', 'e.size = 4 ∧ e.addr ∈ if e.isStore'),
 ('0 < e.size ∧ e.size ≤ 32', '0 < e.size ∧ e.size ≤ 16'),
 ('(if e.isStore then b else s.reg 6)', '(if e.isStore then s.reg 6 else b)'),
 ('(_wrapperLoaded : ∀ i v, ProcessorResizeOrAbort.bs[i]? = some v → entered.mem (wb+BitVec.ofNat 64 i) = v)',
  '(_wrapperLoaded : True)'),
 ('(_wrapperCode : ∀ i < 39,', '(_wrapperCode : ∀ i < 38,'),
 ('(_resizeLoaded : ∀ i v, ProcessorResizeEnter.bs[i]? = some v → m (wb+48+BitVec.ofNat 64 i) = v)',
  '(_resizeLoaded : True)'),
 ('(_heapLoaded : ∀ i v, ProcessorHeap.bs[i]? = some v → m (hb+BitVec.ofNat 64 i) = v)',
  '(_heapLoaded : True)'),
 ('(wb+48).toNat+172 ≤ 2^64', '(wb+48).toNat+171 ≤ 2^64'),
 ('(_local : h ≠ 0)', '(_local : True)'),
 ('(_page : p ≠ 0)', '(_page : True)'),
 ('(_block : b ≠ 0)', '(_block : True)'),
 ('(_ret : ∀ a ∈ [p+16,p+24], ∀ j < 8,', '(_ret : ∀ a ∈ [p+16,p+24], ∀ j < 7,'),
 ('(_heapCode : ∀ a ∈ [p+16,p+24], ∀ i < 392,', '(_heapCode : ∀ a ∈ [p+16,p+24], ∀ i < 391,'),
 ('(_keepWrapper : ∀ a ∈ [p+16,p+24], ∀ i < 39,', '(_keepWrapper : ∀ a ∈ [p+16,p+24], ∀ i < 38,'),
 ('(_keepReturn : ∀ a ∈ [p+16,p+24], ∀ j < 8,', '(_keepReturn : ∀ a ∈ [p+16,p+24], ∀ j < 7,'),
 ('(_savedSeparate : ∀ a ∈ [slot.reg 4-64,p+16,p+24],', '(_savedSeparate : ∀ a ∈ [slot.reg 4-64,p+16],'),
 ('(_allocatorCode : ∀ a ∈ [slot.reg 4-64,p+16,p+24], ∀ i < 177,',
  '(_allocatorCode : ∀ a ∈ [slot.reg 4-64,p+16,p+24], ∀ i < 176,'),
 ('(_resumeCode : ∀ a ∈ [slot.reg 7,slot.reg 7+8,slot.reg 7+16],',
  '(_resumeCode : ∀ a ∈ [slot.reg 7,slot.reg 7+8],'),
 ('(_reserveCode : ∀ a ∈ stores, ∀ i < 518,', '(_reserveCode : ∀ a ∈ stores, ∀ i < 517,'),
 ('(_outer : ∀ a ∈ [p+16,p+24],', '(_outer : ∀ a ∈ [p+16],'),
 ('∀ q ∈ [s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4], ∀ j < 8,',
  '∀ q ∈ [s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4], ∀ j < 7,'),
 ('(_copyCode : ∀ i < 518,', '(_copyCode : ∀ i < 517,'),
 ('(_copyStack : ∀ a ∈ [s.reg 4-120,s.reg 4-112,s.reg 4-104,s.reg 4-16,s.reg 4-8,s.reg 4],',
  '(_copyStack : ∀ a ∈ [s.reg 4-120,s.reg 4-112,s.reg 4-104,s.reg 4-16,s.reg 4-8],'),
 ('(_source : ∀ j < size,', '(_source : ∀ j < size-1,'),
 ('(_apart : 16 < (s.reg 2).toNat →', '(_apart : 15 < (s.reg 2).toNat →'),
 ('→ ∀ j < size, size ≤', '→ ∀ j < size-1, size ≤'),
 ('out.reg 4 = s.reg 4+8', 'out.reg 4 = s.reg 4+16'),
 ('out.rip = s.mem.word (s.reg 4) 8 0', 'out.rip = s.mem.word (s.reg 4) 4 0'),
 ('out.reg 0 = b', 'out.reg 0 = p'),
 ('out.reg 2 = cap', 'out.reg 2 = s.reg 2'),
 ('out.reg 1 = s.reg 2', 'out.reg 1 = s.reg 1'),
 ('out.reg 5 = s.reg 5', 'out.reg 5 = s.reg 6'),
 ('out.reg 3 = s.reg 3', 'True'),
 ('if (a-b).toNat < size then', 'if (a-b).toNat ≤ size then'),
 ('then s.mem (s.reg 6+(a-b)) else frame a', 'then s.mem (s.reg 3+(a-b)) else frame a'),
 ('else frame a', 'else s.mem a'),
 ('max 4 (s.reg 2).toNat', 'max 8 (s.reg 2).toNat'),
 ('Observer.standard', '[]')]

def check_clone_allocate_claims(lean, env):
    check_statement(lean, env, "ProcessorCloneAllocateClaims", clone_allocate_statement_mutations() + [('some (out,es)', 'some (s,es)'),
 ('mid.reg 4 = s.reg 4-152', 'mid.reg 4 = s.reg 4-160'),
 ('mid.rip = base+83', 'mid.rip = base+82'),
 ('mid.reg 3 = s.reg 6', 'mid.reg 3 = s.reg 3'),
 ('mid.reg 5 = 0', 'mid.reg 5 = 1'),
 ('mid.mem = frame', 'mid.mem = s.mem'),
 ('∀ q ∈ allocatedStores, 8 ≤', '∀ q ∈ allocatedStores, 7 ≤'),
 ('mid.mem a = slot.mem a', 'mid.mem a = s.mem a'),
 ('if (s.reg 2).toNat ≤ 16 then', 'if (s.reg 2).toNat ≤ 17 then'),
 ('(ProcessorCopyWideBody.copied base', '(ProcessorCopyBody.copied base'),
 ('footprint e ∧', 'True ∧')])



def check_clone_images_claims(lean, env):
    check_statement(lean, env, "ProcessorCloneImagesClaims", [
        ("(base : W) (s : State) (I : Image) (origin : W),",
         "(base : W) (s : State) (I : Image) (origin : W), origin = base →"),
        ("(∀ i v, I.bytes[i]? = some v → s.mem", "(∀ i v, I.bytes[i+1]? = some v → s.mem"),
        ("s.reg 4-104,s.reg 4-160], ∀ i", "s.reg 4-104], ∀ i"),
        ("∀ i < I.bytes.length,", "∀ i < I.bytes.length-1,"),
        ("8 ≤ (origin+BitVec.ofNat 64 i-a).toNat", "7 ≤ (origin+BitVec.ofNat 64 i-a).toNat"),
        ("(ProcessorCloneEnter.output base s).mem (origin+BitVec.ofNat 64 i) = v",
         "(ProcessorCloneEnter.output base s).mem (origin+BitVec.ofNat 64 (i+1)) = v"),
        ("s.reg 4-24,s.reg 4-48], 8 ≤", "s.reg 4-24], 8 ≤"),
        ("8 ≤ (a-p).toNat", "8 ≤ (a+p).toNat"),
        ("(ProcessorSlots.growthOutput base s).mem a = s.mem a",
         "(ProcessorSlots.growthOutput base s).mem a = s.mem (a+1)"),
        ("let wb := base+992-21808", "let wb := base+991-21808"),
        ("let hb := wb+48-3872", "let hb := wb+48-3864"),
        ("let slot := ProcessorCloneEnter.output base s", "let slot := ProcessorCloneEnter.output (base+1) s"),
        ("let wrapper := ProcessorSlots.growthOutput (base+992) slot",
         "let wrapper := ProcessorSlots.growthOutput (base+991) slot"),
        ("let inner := ProcessorResizeOrAbort.entryOutput wb wrapper",
         "let inner := ProcessorResizeOrAbort.entryOutput (wb+1) wrapper"),
        ("(∀ i v, ProcessorResizeOrAbort.bs[i]? = some v → s.mem (wb+BitVec.ofNat 64 i) = v) →", "True →"),
        ("(∀ i v, ProcessorResizeEnter.bs[i]? = some v → s.mem (wb+48+BitVec.ofNat 64 i) = v) →", "True →"),
        ("(∀ i v, ProcessorHeap.bs[i]? = some v → s.mem (hb+BitVec.ofNat 64 i) = v) →", "True →"),
        ("s.reg 4-176,s.reg 4-168,s.reg 4-184,s.reg 4-208,s.reg 4-224]",
         "s.reg 4-176,s.reg 4-168,s.reg 4-184,s.reg 4-208]"),
        ("∀ i < 39,", "∀ i < 38,"),
        ("∀ i < 172,", "∀ i < 171,"),
        ("∀ i < 392,", "∀ i < 391,"),
        ("8 ≤ (hb+BitVec.ofNat 64 i-p).toNat", "7 ≤ (hb+BitVec.ofNat 64 i-p).toNat"),
        ("wrapper.mem (wb+BitVec.ofNat 64 i) = v", "s.mem (wb+BitVec.ofNat 64 i) = v"),
        ("inner.mem (wb+48+BitVec.ofNat 64 i) = v", "wrapper.mem (wb+48+BitVec.ofNat 64 i) = v"),
        ("inner.mem (hb+BitVec.ofNat 64 i) = v", "s.mem (hb+BitVec.ofNat 64 i) = v"),
    ])


def check_clone_metadata_claims(lean, env):
    check_statement(lean, env, "ProcessorCloneMetadataClaims", [
        ("∀ (base : W) (s t : State),", "∀ (base : W) (s t : State), s = t →"),
        ("let tls := t.reg 14+", "let tls := t.reg 15+"),
        ("base+268825280", "base+268825288"),
        ("let h := t.mem.word tls 8 0", "let h := s.mem.word tls 8 0"),
        ("let k := (t.reg 6+15) >>> 4", "let k := (t.reg 6+7) >>> 4"),
        ("let bin := k*8+(h+32)", "let bin := k*8+(h+24)"),
        ("let page := t.mem.word bin 8 0", "let page := t.mem.word bin 4 0"),
        ("let block := t.mem.word (page+16) 8 0", "let block := t.mem.word (page+8) 8 0"),
        ("let next := t.mem.word block 8 0", "let next := t.mem.word (block+8) 8 0"),
        ("let used := t.mem.word (page+24) 8 0", "let used := t.mem.word (page+16) 8 0"),
        ("s.reg 14 = t.reg 14 →", "s.reg 15 = t.reg 15 →"),
        ("s.reg 6 = t.reg 6 →", "True →"),
        ("[tls,bin,page+16,block,page+24]", "[tls,bin,page+16,page+24]"),
        ("s.mem.word a 8 0 = t.mem.word a 8 0", "s.mem.word a 4 0 = t.mem.word a 4 0"),
        ("ProcessorHeap.localHeap base s = h", "ProcessorHeap.localHeap base s = h+1"),
        ("ProcessorHeap.page base s = page", "ProcessorHeap.page base s = block"),
        ("ProcessorHeap.block base s = block", "ProcessorHeap.block base s = page"),
        ("ProcessorHeap.nextBlock base s = next", "ProcessorHeap.nextBlock base s = next+1"),
        ("ProcessorHeap.used base s = used", "ProcessorHeap.used base s = used+1"),
        ("s.reg 4-120,s.reg 4-112,s.reg 4-104,s.reg 4-160,", "s.reg 4-120,s.reg 4-112,s.reg 4-104,"),
        ("s.reg 4-176,s.reg 4-168,s.reg 4-184,s.reg 4-208,s.reg 4-224]", "s.reg 4-176,s.reg 4-168,s.reg 4-184,s.reg 4-208]"),
        ("∀ j < 8,", "∀ j < 7,"),
        ("8 ≤ (a+BitVec.ofNat 64 j-p).toNat", "7 ≤ (a+BitVec.ofNat 64 j-p).toNat"),
        (".mem.word a 8 0 =\n      s.mem.word a 8 0", ".mem.word a 4 0 =\n      s.mem.word a 4 0"),
        ("ProcessorCloneMetadata.Separate base s →", "True →"),
        ("let before := ProcessorCloneMetadata.initial base s", "let before := s"),
        ("ProcessorHeap.block hb v = ProcessorHeap.block hb before", "ProcessorHeap.block hb v = ProcessorHeap.page hb before"),
    ])


def constant_statement_mutations():
    return [
        ("(u : Nat → Loc → W),", "(u : Nat → Loc → W), base = 0 →"),
        ("(ProcessorRun.image bs).In base s.mem →", "True →"),
        ("s.rip = base →", "s.rip = base+1 →"),
        ("(s.reg 6).toNat = xs.length →", "(s.reg 7).toNat = xs.length →"),
        ("(s.reg 4).toNat < 2^63 ∧", "(s.reg 4).toNat < 2^64 ∧"),
        ("(s.reg 15).toNat+32*frames xs", "(s.reg 15).toNat+16*frames xs"),
        ("32*frames xs ≤ (s.reg 4).toNat+8)", "32*frames xs ≤ (s.reg 4).toNat+16)"),
        ("∀ a ∈ pointers (s.reg 7) xs,", "∀ a ∈ pointers (s.reg 7+1) xs,"),
        ("Bytes s.mem (s.reg 7) xs →\n    (∀ i", "Bytes s.mem (s.reg 6) xs →\n    (∀ i"),
        ("∀ i < 108,", "∀ i < 107,"),
        ("(s.reg 4).toNat ≤ (base+BitVec.ofNat 64 i).toNat)", "(s.reg 4).toNat-8 ≤ (base+BitVec.ofNat 64 i).toNat)"),
        ("runM X86.fetch Observer.standard", "runM X86.fetch []"),
        ("(out.reg 0).toNat = RuntimeConstant", "(out.reg 1).toNat = RuntimeConstant"),
        ("constant_bits (xs.map BitVec.toNat) ∧", "constant_bits (xs.map BitVec.toNat)+1 ∧"),
        ("out.reg 3 = s.reg 3", "out.reg 3 = s.reg 5"),
        ("out.reg 4 = s.reg 4+8", "out.reg 4 = s.reg 4+16"),
        ("out.rip = s.mem.word (s.reg 4) 8 0", "out.rip = s.mem.word (s.reg 4+8) 8 0"),
        ("[0,1,2,4,6,7,10,16,17,18,19]", "[0,1,2,3,4,6,7,10,16,17,18,19]"),
        ("∀ a : W, a.toNat < (s.reg 4).toNat+8-32*frames xs", "∀ a : W, a.toNat < (s.reg 4).toNat+8-16*frames xs"),
        ("out.mem a = s.mem a", "out.mem a = s.mem (a+1)"),
        ("e.isStore = false ∧ e.size = 0", "e.isStore = true ∧ e.size = 0"),
        ("e.isStore = false ∧ e.size = 1", "e.isStore = true ∧ e.size = 1"),
        ("e.addr ∈ pointers (s.reg 7) xs", "e.addr ∈ pointers (s.reg 6) xs"),
        ("e.size = 8 ∧", "e.size = 4 ∧"),
        ("32*frames xs ≤ e.addr.toNat", "16*frames xs ≤ e.addr.toNat"),
        ("e.addr.toNat+8 ≤", "e.addr.toNat+7 ≤"),
        ("if e.isStore then 0 else 8", "if e.isStore then 8 else 8"),
        ("(ProcessorRun.image bs).Runs base e", "(ProcessorRun.image bs).Runs (base+1) e"),
        ("Separate s xs → Bytes", "True → Bytes"),
        ("Bytes out.mem (s.reg 7) xs", "Bytes out.mem (s.reg 7+1) xs"),
        ("frames [] = 1", "frames [] = 0"),
        ("if b.toNat < 128 then 1", "if b.toNat < 127 then 1"),
        ("else frames xs+1", "else frames xs+2"),
        ("m p = b ∧ Bytes", "m (p+1) = b ∧ Bytes"),
        ("Bytes m (p+1) xs", "Bytes m (p+2) xs"),
    ]


def check_constant_claims(lean, env):
    check_statement(lean, env, "ProcessorConstantClaims", constant_statement_mutations())



def check_leb128_claims(lean, env):
    check_statement(lean, env, "ProcessorLeb128Claims", [
        ('(u : Nat → Loc → W),', '(u : Nat → Loc → W), base = 0 →'),
        ('(ProcessorRun.image bs).In base s.mem →', 'True →'),
        ('s.rip = base →', 's.rip = base+1 →'),
        ('(s.reg 6).toNat = xs.length →', '(s.reg 7).toNat = xs.length →'),
        ('(s.reg 2).toNat ≤ 2^32 →', '(s.reg 2).toNat ≤ 2^33 →'),
        ('(s.reg 2).toNat ≤ 128^(depth+1) →', '(s.reg 2).toNat ≤ 128^depth →'),
        ('(s.reg 4).toNat < 2^63 ∧', '(s.reg 4).toNat < 2^64 ∧'),
        ('(s.reg 15).toNat+32*(depth+1)', '(s.reg 15).toNat+16*(depth+1)'),
        ('32*(depth+1) ≤ (s.reg 4).toNat+8)', '32*(depth+1) ≤ (s.reg 4).toNat+16)'),
        ('∀ a ∈ pointers (s.reg 7) xs,', '∀ a ∈ pointers (s.reg 7+1) xs,'),
        ('Bytes s.mem (s.reg 7) xs →\n    (∀ i', 'Bytes s.mem (s.reg 6) xs →\n    (∀ i'),
        ('∀ i < 161,', '∀ i < 160,'),
        ('(s.reg 4).toNat ≤ (base+BitVec.ofNat 64 i).toNat)', '(s.reg 4).toNat-8 ≤ (base+BitVec.ofNat 64 i).toNat)'),
        ('runM X86.fetch Observer.standard', 'runM X86.fetch []'),
        ('RuntimeLeb128.unsigned (s.reg 2).toNat', 'RuntimeLeb128.unsigned (s.reg 1).toNat'),
        ('none => out.reg 0 = 0', 'none => out.reg 0 = 2'),
        ('some (v,k) => out.reg 0 = 1', 'some (v,k) => out.reg 0 = 2'),
        ('(out.reg 2).toNat = v', '(out.reg 0).toNat = v'),
        ('(out.reg 1).toNat = k', '(out.reg 2).toNat = k'),
        ('out.reg 3 = s.reg 3', 'out.reg 3 = s.reg 5'),
        ('out.reg 4 = s.reg 4+8', 'out.reg 4 = s.reg 4+16'),
        ('out.rip = s.mem.word (s.reg 4) 8 0', 'out.rip = s.mem.word (s.reg 4+8) 8 0'),
        ('[0,1,2,4,6,7,16,17,18,19]', '[0,1,2,4,6,7,10,16,17,18,19]'),
        ('∀ a : W, a.toNat < (s.reg 4).toNat+8-32*(depth+1)', '∀ a : W, a.toNat < (s.reg 4).toNat+8-16*(depth+1)'),
        ('out.mem a = s.mem a', 'out.mem a = s.mem (a+1)'),
        ('e.isStore = false ∧ e.size = 0', 'e.isStore = true ∧ e.size = 0'),
        ('e.isStore = false ∧ e.size = 1', 'e.isStore = true ∧ e.size = 1'),
        ('e.addr ∈ pointers (s.reg 7) xs', 'e.addr ∈ pointers (s.reg 6) xs'),
        ('e.size = 8 ∧', 'e.size = 4 ∧'),
        ('32*(depth+1) ≤ e.addr.toNat', '32*depth ≤ e.addr.toNat'),
        ('e.addr.toNat+8 ≤', 'e.addr.toNat+7 ≤'),
        ('if e.isStore then 0 else 8', 'if e.isStore then 8 else 8'),
        ('(ProcessorRun.image bs).Runs base e', '(ProcessorRun.image bs).Runs (base+1) e'),
        ('Separate s xs depth → Bytes', 'True → Bytes'),
        ('Bytes out.mem (s.reg 7) xs', 'Bytes out.mem (s.reg 7+1) xs'),
    ])
    check_statement(lean, env, "ProcessorLeb128U32Claims", [
        ('s.reg 2 = 2^32 →', 's.reg 2 = 2^31 →'),
        ('RuntimeLeb128.u32_prefix (xs.map BitVec.toNat)', 'RuntimeLeb128.unsigned (2^31) (xs.map BitVec.toNat)'),
        ('(u : Nat → Loc → W),', '(u : Nat → Loc → W), base = 0 →'),
        ('(ProcessorRun.image bs).In base s.mem →', 'True →'),
        ('s.rip = base →', 's.rip = base+1 →'),
        ('(s.reg 6).toNat = xs.length →', '(s.reg 7).toNat = xs.length →'),
        ('(s.reg 4).toNat < 2^63 ∧', '(s.reg 4).toNat < 2^64 ∧'),
        ('(s.reg 15).toNat+160', '(s.reg 15).toNat+80'),
        ('160 ≤ (s.reg 4).toNat+8)', '160 ≤ (s.reg 4).toNat+16)'),
        ('∀ a ∈ pointers (s.reg 7) xs,', '∀ a ∈ pointers (s.reg 7+1) xs,'),
        ('Bytes s.mem (s.reg 7) xs →\n    (∀ i', 'Bytes s.mem (s.reg 6) xs →\n    (∀ i'),
        ('∀ i < 161,', '∀ i < 160,'),
        ('(s.reg 4).toNat ≤ (base+BitVec.ofNat 64 i).toNat)', '(s.reg 4).toNat-8 ≤ (base+BitVec.ofNat 64 i).toNat)'),
        ('runM X86.fetch Observer.standard', 'runM X86.fetch []'),
        ('none => out.reg 0 = 0', 'none => out.reg 0 = 2'),
        ('some (v,k) => out.reg 0 = 1', 'some (v,k) => out.reg 0 = 2'),
        ('(out.reg 2).toNat = v', '(out.reg 0).toNat = v'),
        ('(out.reg 1).toNat = k', '(out.reg 2).toNat = k'),
        ('out.reg 3 = s.reg 3', 'out.reg 3 = s.reg 5'),
        ('out.reg 4 = s.reg 4+8', 'out.reg 4 = s.reg 4+16'),
        ('out.rip = s.mem.word (s.reg 4) 8 0', 'out.rip = s.mem.word (s.reg 4+8) 8 0'),
        ('[0,1,2,4,6,7,16,17,18,19]', '[0,1,2,4,6,7,10,16,17,18,19]'),
        ('∀ a : W, a.toNat < (s.reg 4).toNat+8-160', '∀ a : W, a.toNat < (s.reg 4).toNat+8-80'),
        ('out.mem a = s.mem a', 'out.mem a = s.mem (a+1)'),
        ('e.isStore = false ∧ e.size = 0', 'e.isStore = true ∧ e.size = 0'),
        ('e.isStore = false ∧ e.size = 1', 'e.isStore = true ∧ e.size = 1'),
        ('e.addr ∈ pointers (s.reg 7) xs', 'e.addr ∈ pointers (s.reg 6) xs'),
        ('e.size = 8 ∧', 'e.size = 4 ∧'),
        ('160 ≤ e.addr.toNat', '128 ≤ e.addr.toNat'),
        ('e.addr.toNat+8 ≤', 'e.addr.toNat+7 ≤'),
        ('if e.isStore then 0 else 8', 'if e.isStore then 8 else 8'),
        ('(ProcessorRun.image bs).Runs base e', '(ProcessorRun.image bs).Runs (base+1) e'),
    ])


def check_immediate_claims(lean, env):
    check_statement(lean, env, "ProcessorImmediateClaims", [
        ('(u : Nat → Loc → W),', '(u : Nat → Loc → W), base = 0 →'),
        ('(ProcessorRun.image bs).In base s.mem →', 'True →'),
        ('(ProcessorRun.image ProcessorLeb128.bs).In (base-49980) s.mem →', 'True →'),
        ('s.rip = base →', 's.rip = base+1 →'),
        ('(s.mem.word (s.reg 4+80) 8 0).toNat = xs.length', '(s.mem.word (s.reg 4+72) 8 0).toNat = xs.length'),
        ('(s.reg 4).toNat < 2^63', '(s.reg 4).toNat < 2^64'),
        ('(s.reg 15).toNat+160 ≤', '(s.reg 15).toNat+128 ≤'),
        ('∀ a ∈ pointers (s.mem.word (s.reg 4+72) 8 0) xs,', '∀ a ∈ pointers (s.mem.word (s.reg 4+80) 8 0) xs,'),
        ('Bytes s.mem (s.mem.word (s.reg 4+72) 8 0) xs →', 'Bytes s.mem (s.mem.word (s.reg 4+80) 8 0) xs →'),
        ('∀ i < 59,', '∀ i < 58,'),
        ('∀ i < 161,', '∀ i < 160,'),
        ('runM X86.fetch Observer.standard', 'runM X86.fetch []'),
        ('RuntimeLeb128.u32_prefix (xs.map BitVec.toNat)', 'RuntimeLeb128.unsigned (2^31) (xs.map BitVec.toNat)'),
        ('out.rip = base+2287', 'out.rip = base+2286'),
        ('out.reg 0 = 0 ∧', 'out.reg 0 = 2 ∧'),
        ('out.reg 10 = 0', 'out.reg 10 = 2'),
        ('s.mem (s.reg 4+168) = 17', 'out.mem (s.reg 4+168) = 17'),
        ('then base+59 else base+218', 'then base+218 else base+59'),
        ('out.reg 0 = 1 ∧', 'out.reg 0 = 2 ∧'),
        ('out.reg 10 = 1 ∧', 'out.reg 10 = 2 ∧'),
        ('(out.reg 2).toNat = v', '(out.reg 0).toNat = v'),
        ('(out.reg 9).toNat = v', '(out.reg 8).toNat = v'),
        ('(out.reg 5).toNat = v', '(out.reg 6).toNat = v'),
        ('(out.reg 1).toNat = k', '(out.reg 2).toNat = k'),
        ('out.reg 3 = s.reg 3', 'out.reg 3 = s.reg 5'),
        ('out.reg 4 = s.reg 4', 'out.reg 4 = s.reg 4+8'),
        ('[0,1,2,4,5,6,7,9,10,16,17,18,19]', '[0,1,2,4,5,6,7,9,10,11,16,17,18,19]'),
        ('∀ a : W, a.toNat < (s.reg 4).toNat-160', '∀ a : W, a.toNat < (s.reg 4).toNat-128'),
        ('out.mem a = s.mem a', 'out.mem a = s.mem (a+1)'),
        ('(e.isStore = false ∧ e.size = 0)', '(e.isStore = true ∧ e.size = 0)'),
        ('e.addr ∈ pointers (s.mem.word (s.reg 4+72) 8 0) xs', 'e.addr ∈ pointers (s.mem.word (s.reg 4+80) 8 0) xs'),
        ('(e.size = 8 ∧ (s.reg 4).toNat-160', '(e.size = 4 ∧ (s.reg 4).toNat-160'),
        ('(s.reg 4).toNat-160 ≤ e.addr.toNat', '(s.reg 4).toNat-128 ≤ e.addr.toNat'),
        ('e.addr.toNat+8 ≤ (s.reg 4).toNat', 'e.addr.toNat+8 ≤ (s.reg 4).toNat+8'),
        ('[s.reg 4+72,s.reg 4+80]', '[s.reg 4+80,s.reg 4+88]'),
        ('e.addr = s.reg 4+168', 'e.addr = s.reg 4+169'),
        ('(ProcessorRun.image bs).Runs base e', '(ProcessorRun.image bs).Runs (base+1) e'),
        ('(ProcessorRun.image ProcessorLeb128.bs).Runs (base-49980) e', '(ProcessorRun.image ProcessorLeb128.bs).Runs (base-49979) e'),
        ('Separate s xs → Bytes s.mem', 'True → Bytes s.mem'),
        ('Bytes out.mem (pointer s) xs', 'Bytes out.mem (pointer s+1) xs'),
    ])


def check_statement(lean, env, module, mutations, cwd=None):
    source = (ROOT / f"tests/{module}.lean").read_text()
    subprocess.run([*lean, "--stdin"], cwd=cwd, env=env, input=source, text=True, check=True)
    for before, after in mutations:
        if source.count(before) != 1:
            raise ValueError(f"Stale processor claim mutation: {before}")

    def reject(pair):
        before, after = pair
        changed = subprocess.run([*lean, "--stdin"], cwd=cwd, env=env, input=source.replace(before, after),
                                 text=True, capture_output=True)
        if changed.returncode != 1 or "error: Type mismatch" not in changed.stdout:
            raise ValueError(f"Expected type mismatch for {after}: {changed.stdout} {changed.stderr}")
        return before, after

    # Each process reads the same compiled imports and checks its own stdin.
    # Bound memory use and report results in the original mutation order.
    with ThreadPoolExecutor(max_workers=2) as pool:
        for before, after in pool.map(reject, mutations):
            print(f"Rejected processor claim change: {before} -> {after}", flush=True)


if __name__ == "__main__":
    main()
