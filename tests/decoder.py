# SPDX-License-Identifier: Apache-2.0
"""Exercise the compiled decoders and validator with WebAssembly wg-1.0 fixtures."""

import json
from pathlib import Path
import re
from statistics import median
import struct
import subprocess
import sys
from time import perf_counter_ns

from lean_bytes import lean_bytes
from context_cases import (
    bad_globals, bad_sections, calling_start, constants, custom, global_get, header, imported_context,
    imported_start, indirect_writer, missing_imports, name_cases, origin, padded_whole, parts, relay, resource_section,
    resources, small_section, start_cases, start_relay, trapping_start, updating_provider, whole,
    write_return, write_trap,
)


def load_segments(image, rows):
    """Check the load layout emitted by the pinned static PIE linker."""
    loads = [row for row in rows if row[0] == "LOAD"]
    if [row[6:-1] for row in loads] != [["R"], ["R", "E"], ["RW"]] or any(
            row[0] == "INTERP" for row in rows):
        raise SystemExit("Expected three static PIE segments for constants, code and data")
    # This build maps file offsets at the same virtual offsets. Only the
    # last segment has zero-filled pages. No page belongs to two mappings.
    end = 0
    for row in loads:
        offset, addr, _, size, memory = (int(field, 16) for field in row[1:6])
        if (offset != addr or addr != end or addr % 4096 or not 0 < size <= memory
                or offset + size > len(image) or addr + memory > 2**64
                or (row != loads[-1] and size != memory)):
            raise SystemExit("Unexpected ELF load mapping")
        end = addr + memory
    text, data = (int(row[2], 16) for row in loads[1:])

    return text, data, end


def check_relocations(image, segments, startup, source):
    def constant(name):
        value, = re.findall(rf"^def {name} : Nat := (0x[0-9a-f]+)$", source, re.MULTILINE)
        return int(value, 16)

    # The static startup code uses RIP-relative addresses, not section
    # names or the dynamic linker's choice of relocation table.
    text, data, end = segments
    first, stop = constant("first"), constant("stop")
    if not first < stop <= text or (stop - first) % 24:
        raise SystemExit("Expected complete Elf64_Rela records in read-only memory")
    for dest, info, addend in struct.iter_unpack("<QQQ", image[first:stop]):
        if info != 8 or not data <= dest <= end - 8 or addend >= end:
            raise SystemExit(f"Unexpected relative relocation at {dest:#x}")
    pc, code = constant("entry"), lean_bytes(source, "code")
    addr, body = startup
    if addr != int.from_bytes(image[24:32], "little") or not addr <= pc <= addr + len(body) - len(code):
        raise SystemExit("Expected the relocation loop in the ELF entry point _start")
    if image[pc:pc + len(code)] != code:
        raise SystemExit("Relocation loop differs from Lean")
    print(f"Matched {len(code)} startup bytes and checked {(stop - first) // 24} relative relocations")


def check_native_code(executable):
    """Match the proved code and relative call targets in the executable ELF segment."""
    lean = Path(__file__).resolve().parents[1] / "lean"
    image = executable.read_bytes()
    if image[:7] != b"\x7fELF\x02\x01\x01" or image[16:20] != b"\x03\x00\x3e\x00":
        raise SystemExit("Expected a little-endian x86-64 position-independent ELF")
    listing = subprocess.check_output(["readelf", "-Wls", executable], text=True)
    rows = [line.split() for line in listing.splitlines() if line.strip()]
    segments = load_segments(image, rows)
    text, data, end = segments

    def locate(symbol, size=None, address=None):
        matches = [row for row in rows if row[-1] == symbol and row[3:5] == ["FUNC", "GLOBAL"]]
        if size is not None:
            matches = [row for row in matches if int(row[2]) == size]
        if address is not None:
            matches = [row for row in matches if int(row[1], 16) == address]
        if len(matches) != 1:
            raise SystemExit(f"Missing or duplicate {symbol}")
        size = int(matches[0][2])
        if size <= 0:
            raise SystemExit(f"Unexpected size of {symbol}")
        address = int(matches[0][1], 16)
        if not text <= address <= data - size:
            raise SystemExit(f"Expected {symbol} in the executable segment")
        return address, image[address:address + size]

    def match(symbol, source, name="code", *, address=None):
        expected = lean_bytes(source, name)
        address, data = locate(symbol, address=address)
        if data != expected:
            raise SystemExit(f"Executable bytes for {symbol} differ from Lean")
        print(f"Matched {len(expected)} bytes of {symbol} at {address:#x} against Lean")
        return address

    def relative_offset(source, name):
        offset, = re.findall(rf"^def {name}Offset : (?:Nat|Int) := (-?[0-9]+)$", source, re.MULTILINE)
        return int(offset)

    def check_target(source, name, entry, target):
        if target - entry != relative_offset(source, name):
            raise SystemExit(f"{name} relative target differs from Lean")

    def check_blocks(symbol, address, body, blocks):
        cursor = 0
        for name, source in blocks:
            start = relative_offset(source, name)
            expected = lean_bytes(source, name + "Code")
            if start != cursor:
                raise SystemExit(f"Unexpected offset for {symbol}'s {name} block")
            if body[start:start + len(expected)] != expected:
                raise SystemExit(f"Executable bytes for {symbol}'s {name} block differ from Lean")
            cursor = start + len(expected)
        if cursor != len(body):
            raise SystemExit(f"Unmatched bytes at end of {symbol}")
        print(f"Matched {cursor} bytes of {symbol} at {address:#x} against Lean")

    check_relocations(image, segments, locate("_start"), (lean / "Relocate.lean").read_text())
    lookup = (lean / "Lookup.lean").read_text()
    provider = match("wasm::linking::provider", lookup)
    compare_bytes = match("rattle_compare", (lean / "Compare.lean").read_text())
    check_target(lookup, "compare", provider, compare_bytes)
    match("wasm::integer::constant", (lean / "Constant.lean").read_text())
    match("wasm::integer::unary", (lean / "Unary.lean").read_text())
    match("wasm::memory::load", (lean / "Load.lean").read_text())
    store = (lean / "Write.lean").read_text()
    commit = match("wasm::memory::commit", store, "commitCode")
    write = match("wasm::memory::write", store)
    put = match("wasm::memory::put", store, "putCode")
    check_target(store, "write", commit, write)
    check_target(store, "put", write, put)
    # The two Vec::resize specializations share a symbol name in this ELF.
    resize = "alloc::vec::editing::impl-Vec-T-A::resize"
    check_target(store, "slots", put, locate(resize, 292)[0])
    check_target(store, "bytes", put, locate(resize, 242)[0])
    check_target(store, "copy", put, locate("rattle_copy")[0])
    accepts = match("wasm::execute::accepts", (lean / "Arguments.lean").read_text())
    output = (lean / "Output.lean").read_text()
    writer = match("wasm::execute::write_byte", output)
    wrapper_source = (lean / "ResizeOrAbort.lean").read_text()
    resize = match("alloc::vec::buffer::resize_or_abort", wrapper_source)
    resize_source = (lean / "Resize.lean").read_text()
    resize_entry = match("alloc::vec::buffer::resize", resize_source)
    check_target(wrapper_source, "resize", resize, resize_entry)
    check_target(wrapper_source, "overflow", resize, locate("_overflow")[0])
    check_target(wrapper_source, "oom", resize, locate("alloc::alloc::out_of_memory")[0])
    heap_source = (lean / "Heap.lean").read_text()
    heap_entry = match("heap::alloc::impl-Allocator-for-Heap::allocate", heap_source)
    check_target(resize_source, "allocator", resize_entry, heap_entry)
    heap_slots = [row for row in rows if row[-1] == "heap::HEAP" and row[3:5] == ["OBJECT", "GLOBAL"]]
    if len(heap_slots) != 1 or int(heap_slots[0][2]) != 8:
        raise SystemExit("Expected one eight-byte heap::HEAP object")
    heap_slot = int(heap_slots[0][1], 16)
    if not data <= heap_slot <= end - 8:
        raise SystemExit("Expected heap::HEAP in the writable segment")
    check_target(heap_source, "tls", heap_entry, heap_slot)
    print(f"Matched heap::HEAP slot at {heap_slot:#x} against Lean")
    check_target(output, "resize", writer, resize)
    dispatch = (lean / "Dispatch.lean").read_text()
    entry = match("wasm::integer::binary", dispatch, "caller")
    compare = match("wasm::integer::compare", (lean / "Native.lean").read_text())
    check_target(dispatch, "compare", entry, compare)
    arithmetic = (lean / "Arithmetic.lean").read_text()
    division = (lean / "Division.lean").read_text()
    for width in ("32", "64"):
        binary = match("wasm::integer::binary" + width, arithmetic, "code" + width)
        divide = match("wasm::integer::divide" + width, division, "code" + width)
        check_target(dispatch, "binary" + width, entry, binary)
        check_target(arithmetic, "divide" + width, binary, divide)

    wrapper = (lean / "Wrapper.lean").read_text()
    entry = match("wasm::command", wrapper)
    target, body = locate("wasm::execute::invoke")
    check_target(wrapper, "invoke", entry, target)
    invoke = (lean / "Invoke.lean").read_text()

    transfer = (lean / "Transfer.lean").read_text()
    check_blocks("wasm::execute::invoke", target, body, [
        ("setup", transfer), ("head", invoke), ("cleanup", transfer), ("duplicate", invoke),
        ("kind", invoke), ("module", transfer), ("host", invoke), ("buffer", transfer),
        ("sink", transfer), ("provider", invoke), ("reload", transfer), ("back", invoke),
        ("start", transfer), ("main", invoke), ("args", transfer), ("requests", invoke),
        ("abort", transfer),
    ])

    allocator = "heap::alloc::impl-Allocator-for-Heap::"
    check_target(transfer, "overflow", target, locate("_overflow")[0])
    check_target(transfer, "allocate", target, locate(allocator + "allocate")[0])
    check_target(transfer, "free", target, locate(allocator + "deallocate")[0])
    check_target(transfer, "oom", target, locate("alloc::alloc::out_of_memory")[0])
    check_target(transfer, "instantiate", target, locate("wasm::execute::instantiate")[0])
    check_target(transfer, "input", target, locate("wasm::execute::input_provider")[0])
    check_target(transfer, "output", target, locate("wasm::execute::output_provider")[0])
    check_target(invoke, "lookup", target, provider)
    batch, body = locate("wasm::execute::requests")
    check_target(invoke, "batch", target, batch)
    request = (lean / "Request.lean").read_text()
    resolution = (lean / "Resolution.lean").read_text()
    report = (lean / "RequestCode.lean").read_text()
    check_blocks("wasm::execute::requests", batch, body, [
        ("setup", request), ("head", request), ("missing", report), ("index", request),
        ("late", report), ("selector", request), ("failed", report), ("bounds", request),
        ("invalid", report), ("function", request), ("noFunc", report), ("address", resolution),
        ("arguments", request), ("call", resolution), ("fault", report), ("returned", report),
        ("resume", request), ("global", request), ("noGlobal", report), ("read", resolution),
        ("noValue", report), ("push", report), ("again", request), ("finish", report),
    ])
    run_code = (lean / "Run.lean").read_text()
    run = match("wasm::execute::run", run_code)
    evaluate_code = (lean / "Evaluate.lean").read_text()
    evaluate = match("wasm::execute::evaluate", evaluate_code)
    check_target(resolution, "run", batch, run)
    check_target(run_code, "accepts", run, accepts)
    clone_code = (lean / "Clone.lean").read_text()
    clone = match("alloc::vec::editing::with_clones", clone_code)
    check_target(clone_code, "clone", run, clone)
    # Three add_slots specializations have the same size.
    match("alloc::vec::slots::impl-Vec-Slot-T-A::add_slots", clone_code, "slotsCode",
          address=clone + relative_offset(clone_code, "slots"))
    check_target(clone_code, "spare", clone, locate("alloc::vec::impl-Vec-T-A::clone_into_spare", 461)[0])
    check_target(run_code, "evaluate", run, evaluate)
    cycle, body = locate("wasm::execute::cycle")
    check_target(evaluate_code, "cycle", evaluate, cycle)
    cycle_code = (lean / "CycleCode.lean").read_text()
    check_blocks("wasm::execute::cycle", cycle, body, [
        (name, cycle_code) for name in ("start", "output", "write", "input", "read", "wasm", "step")
    ])
    check_target(cycle_code, "writer", cycle, writer)
    resume, body = locate("wasm::execute::resume")
    check_target(cycle_code, "resume", cycle, resume)
    resume_code = (lean / "ResumeCode.lean").read_text()
    check_blocks("wasm::execute::resume", resume, body, [
        (name, resume_code) for name in ("start", "finish", "restore")
    ])
    instruction, body = locate("wasm::execute::instruction")
    check_target(cycle_code, "instruction", cycle, instruction)
    instruction_code = (lean / "InstructionCode.lean").read_text()
    check_blocks("wasm::execute::instruction", instruction, body, [
        (name, instruction_code) for name in ("start", "immediate", "dynamic", "direct", "enter",
                                               "tick", "failure", "resume", "cleanup", "bad")
    ])
    leb = (lean / "Leb128.lean").read_text()
    check_target(leb, "decode", instruction, match("wasm::leb128::decode", leb))
    indirect = (lean / "IndirectCode.lean").read_text()
    resolve = match("wasm::indirect::resolve", indirect, "resolveCode")
    check_target(instruction_code, "resolve", instruction, resolve)
    check_target(indirect, "lookup", resolve, match("wasm::indirect::lookup", indirect, "lookupCode"))
    matches = match("wasm::linking::matches", indirect, "matchesCode")
    check_target(indirect, "matches", resolve, matches)
    equal = match("core::cmp::impl-PartialEq-for-A-2::eq", indirect, "equalCode")
    check_target(indirect, "equal", matches, equal)
    runs = match("core::cmp::scalars::impl-Runs-for-u8::are_equal", indirect, "runsCode")
    check_target(indirect, "runs", equal, runs)
    entry, body = locate("wasm::execute::enter")
    check_target(instruction_code, "entry", instruction, entry)
    enter = (lean / "EnterCode.lean").read_text()
    check_blocks("wasm::execute::enter", entry, body, [
        (name, enter) for name in ("select", "split", "push", "bad")
    ])
    check_target(enter, "capacity", entry, locate("alloc::vec::impl-Vec-T-A::with_capacity_in", 125)[0])
    check_target(enter, "move", entry, locate("alloc::vec::shifting::impl-Vec-T-A::move_tail_to", 570)[0])
    check_target(enter, "abort", entry, locate("core::panicking::abort")[0])
    tick, body = locate("wasm::execute::tick")
    check_target(instruction_code, "action", instruction, tick)
    tick_code = (lean / "TickCode.lean").read_text()
    check_blocks("wasm::execute::tick", tick, body, [
        (name, tick_code) for name in ("start", "control", "ordinary")
    ])
    check_target(tick_code, "branch", tick, locate("wasm::control::branch")[0])
    check_target(tick_code, "advance", tick, locate("wasm::execute::advance")[0])
    check_target(report, "resize", batch, resize)
    check_target(request, "lookup", batch, provider)
    exports = (lean / "Export.lean").read_text()
    exported = match("wasm::linking::exported", exports)
    check_target(request, "export", batch, exported)
    check_target(exports, "compare", exported, compare_bytes)
    destructor = "alloc::vec::impl-Drop-for-Vec-T-A::drop"
    check_target(invoke, "drop", target, locate(destructor, 74)[0])
    # Several monomorphizations share the same name and size.
    for name, size in (("memories", 75), ("globals", 63), ("entries", 84), ("channel", 57)):
        locate(destructor, size, target + relative_offset(transfer, name))
    for name, size in (("labels", 63), ("locals", 63), ("frames", 75)):
        locate(destructor, size, evaluate + relative_offset(evaluate_code, name))


def run(data, status, output, *args, stderr=b""):
    result = subprocess.run([sys.argv[1], *args], input=data, capture_output=True, timeout=5)
    if (result.returncode, result.stdout, result.stderr) != (status, output, stderr):
        module = data.hex(" ") if len(data) <= 1024 else f"{len(data)} bytes starting with {data[:32].hex()}"
        raise SystemExit(
            f"{args} {module} expected {(status, output, stderr)}, "
            f"got {(result.returncode, result.stdout, result.stderr)}"
        )


def check_fuel(data, steps, expected, *args, pages=0):
    """Replaying with exactly the reported usage must preserve the whole report."""
    written = len(expected) if "--output" in args else 0
    usage = f"fuel={steps} memory_pages={pages} output_bytes={written}\n".encode()
    for limit in (2**64 - 1, steps):
        run(data, 0, expected, "--usage", "--fuel", str(limit), *args, stderr=usage)
    run(data, 0, expected, "--usage", *args, stderr=usage)
    if steps:
        run(data, 4, b"", "--usage", "--fuel", str(steps - 1), *args)


def benchmark(label, data, output, *args):
    """Time the CLI, including process startup and module validation."""
    run(data, 0, output, *args)
    samples = []
    for _ in range(5):
        start = perf_counter_ns()
        run(data, 0, output, *args)
        samples.append(perf_counter_ns() - start)
    print(f"{label} median {median(samples) / 1e6:.2f} ms over 5 runs")


def check_u32(data, expected):
    if expected is None:
        run(data, 1, b"")
    else:
        run(data, 0, b"%d %d\n" % expected)


def check_sections(data, count):
    if count is None:
        run(data, 1, b"", "--sections")
    else:
        run(data, 0, b"%d\n" % count, "--sections")


def check_declarations(mode, data, expected):
    if expected is None:
        run(data, 1, b"", mode)
    else:
        run(data, 0, expected, mode)


def module_bytes(source):
    # These pinned cases use only ASCII and escaped bytes in their strings.
    code = re.sub(r";;.*", "", source).split(")", 1)[0]
    strings = re.findall(r'"([^"]*)"', code)
    return re.sub(
        rb"\\([0-9a-fA-F]{2})", lambda m: bytes([int(m[1], 16)]), "".join(strings).encode("ascii")
    )


def check_u32_suite(source):
    # In the pinned file the last padded field in each unsigned module is
    # the subject of the case. A memory minimum may share a string with flags.
    field = re.compile(r'"(?:\\0[01])?((?:\\[89a-f][0-9a-f])+(?:\\[0-7][0-9a-f]))"')
    counts = []
    signatures = imports = functions = memories = exports = elements = data_segments = 0
    code_counts = memargs = 0
    for section in source.split(";; Unsigned ")[1:]:
        modules = section.split(";; Signed ")[0].split("(module binary")[1:]
        malformed = "(assert_malformed" in section
        counts.append(len(modules))
        for module in modules:
            data = bytes.fromhex(field.findall(module)[-1].replace("\\", ""))
            # All valid cases in this file pad a single seven-bit value.
            check_u32(data, None if malformed else (data[0] - 128, len(data)))
            if ";; func type" in module and ";; num params" in module:
                # The same signature with a padded, overlong or overflowing count.
                output = None if malformed else b"(func (param i32 i64) (result i32))\n"
                check_declarations("--types", module_bytes(module), output)
                signatures += 1
            if ";; import signature index" in module:
                output = b'(import "spectest" "print_i32" (func (type 0)))\n'
                check_declarations("--imports", module_bytes(module), None if malformed else output)
                imports += 1
            if ";; function 0 signature index" in module:
                output = None if malformed else b"(func (type 0))\n"
                check_declarations("--functions", module_bytes(module), output)
                functions += 1
            if ";; num functions" in module:
                output = None if malformed else b"(code (end))\n"
                check_declarations("--code", module_bytes(module), output)
                code_counts += 1
            if ";; alignment " in module:
                # These cases have an overlong or overflowing alignment or offset.
                check_declarations("--code", module_bytes(module), None)
                memargs += 1
            if ";; minimum 2" in module or ";; no max, minimum 2" in module:
                output = b"(memory 2 2)\n" if ";; max 2" in module else b"(memory 2)\n"
                check_declarations("--memories", module_bytes(module), None if malformed else output)
                memories += 1
            if ";; export func index" in module:
                output = None if malformed else b'(export "f1" (func 0))\n'
                check_declarations("--exports", module_bytes(module), output)
                exports += 1
            if ";; Table index 0" in module:
                output = None if malformed else b"(elem 0 (i32.const 00))\n"
                check_declarations("--elements", module_bytes(module), output)
                elements += 1
            if ";; Memory index 0" in module:
                output = None if malformed else b'(data 0 (i32.const 00) "")\n'
                check_declarations("--data", module_bytes(module), output)
                data_segments += 1
    if counts != [17, 19, 25]:
        raise SystemExit(f"unexpected unsigned case counts {counts}")
    cases = signatures, imports, functions, memories, exports, elements, data_segments, code_counts, memargs
    if cases != (6, 9, 3, 10, 6, 3, 3, 3, 12):
        raise SystemExit(f"unexpected LEB128 case counts {cases}")
    print(f"Passed {sum(counts)} unsigned fields from binary-leb128.wast")


def check_headers(source):
    # The initial group in binary.wast consists of single-line modules
    # containing ASCII and escaped bytes, sometimes split across strings.
    cases = source.split(";; call_indirect", 1)[0]
    counts = [0, 0]
    for line in cases.splitlines():
        if not line.startswith("("):
            continue
        malformed = line.startswith("(assert_malformed")
        counts[malformed] += 1
        check_sections(module_bytes(line), None if malformed else 0)
        check_declarations("--module", module_bytes(line), None if malformed else b"")
    if counts != [4, 28]:
        raise SystemExit(f"unexpected header case counts {counts}")
    print(f"Passed {sum(counts)} header cases from binary.wast")


try:
    check_native_code(Path(sys.argv[1]))
except SystemExit as mismatch:
    # Only the second compiler run is exploratory. Its behavior must still match.
    if sys.argv[5:] != ["--compare-native"]:
        raise
    print(f"Native comparison stopped at the first difference: {mismatch}")
fixtures = Path(sys.argv[2])
leb128 = (fixtures / "binary-leb128.wast").read_text()
check_u32_suite(leb128)
for size in range(5):
    check_u32(b"\x80" * size, None)
    check_u32(b"\x80" * size + b"\x01\xff", (1 << (7 * size), size + 1))
check_u32(b"\x00\x80", (0, 1))
check_u32(b"\x7f\x00", (127, 1))
check_u32(b"\xe5\x8e\x26\xff", (624485, 3))
for last in range(256):
    expected = (((last + 1) << 28) - 1, 5) if last < 16 else None
    check_u32(b"\xff" * 4 + bytes([last]), expected)
print("Passed prefix, truncation and all 256 fifth-byte checks")

binary = (fixtures / "binary.wast").read_text()
check_headers(binary)

types = b"\x01\x01\x00"
data_section = b"\x0b\x01\x00"
check_sections(header + custom * 2 + types + custom + data_section + custom, 6)
check_sections(header + b"".join(bytes([i, 1, 0]) for i in range(1, 12)), 11)
check_sections(header + b"\x01\x81\x80\x80\x80\x00\x00" + custom, 2)
check_sections(header + b"\x00\x80\x01" + b"\x00" + b"\xff" * 127 + types, 2)
# The outer reader accepts even an empty payload and must still make progress.
check_sections(header + b"\x00\x00" * 4096, 4096)
for bad in (
    types + types,
    types + custom + types,
    data_section + custom + types,
    b"\x0c\x00",
    b"\x80\x00\x00",
    b"\x01",
    b"\x01\x80",
    b"\x01\x80\x80\x80\x80\x80\x00",
    b"\x01\x80\x80\x80\x80\x10",
    b"\x01\xff\xff\xff\xff\x0f",
    b"\x01\x02\x00",
    types + b"\x02",
):
    check_sections(header + bad, None)
    check_declarations("--module", header + bad, None)
run(header, 2, b"", "--unknown")
run(header, 2, b"", "--sections", "extra")
run(header, 2, b"", "--module", "extra")
print("Passed section order, size, truncation and progress checks")

for name, following, mode, size in (
    ("Type", "Import", "--types", 3),
    ("Import", "Table", "--imports", 3),
    ("Table", "Memory", "--tables", 2),
    ("Memory", "Global", "--memories", 2),
    ("Global", "Export", "--globals", 3),
    ("Export", "elem segment", "--exports", 3),
    ("elem segment", "data segment", "--elements", 3),
    ("data segment", "br_table target", "--data", 5),
):
    counts = binary.split(f"\n;; {name} count can be", 1)[1]
    counts = counts.split(f"\n;; {following} count can be", 1)[0]
    cases = counts.split("(module binary")[1:]
    if len(cases) != size:
        raise SystemExit(f"unexpected {name} case count {len(cases)}")
    for i, case in enumerate(cases):
        check_declarations(mode, module_bytes(case), b"" if i == 0 else None)
print("Passed section counts and LEB128 fields in their enclosing modules")

check_declarations("--types", header, b"")
check_declarations("--types", header + custom + data_section, b"")
payload = b"\x03\x60\x00\x00\x60\x04\x7f\x7e\x7d\x7c\x01\x7c\x60\x00\x01\x7e"
type_section = b"\x01" + bytes([len(payload)]) + payload
expected_types = b"(func)\n(func (param i32 i64 f32 f64) (result f64))\n(func (result i64))\n"
check_declarations("--types", header + custom + type_section + custom + data_section, expected_types)
check_declarations("--types", header + type_section + types, None)
check_declarations("--types", header + type_section + b"\x02", None)
check_declarations("--types", header + b"\x01\x05\x81\x00\x60\x00\x00", b"(func)\n")
check_declarations(
    "--types",
    header + b"\x01\x85\x01\x01\x60\x80\x01" + b"\x7d" * 128 + b"\x00",
    b"(func (param" + b" f32" * 128 + b"))\n",
)
check_declarations("--types", header + b"\x01\x82\x03\x80\x01" + b"\x60\x00\x00" * 128, b"(func)\n" * 128)
for bad in (
    b"",
    b"\x00\x00",
    b"\xff\xff\xff\xff\x0f",
    b"\x01\x5f\x00\x00",
    b"\x01\x60\x01",
    b"\x01\x60\x01\x7f",
    b"\x01\x60\x01\x7b\x00",
    b"\x01\x60\x01\x80\x00",
    b"\x01\x60\x00\x01\x40",
    b"\x01\x60\x00\x01",
    b"\x01\x60\xff\xff\xff\xff\x0f",
    b"\x02\x60\x00\x00\x60\x00\x02\x7f\x7e",
):
    # A missing field must never consume the next section's bytes.
    module = header + b"\x01" + bytes([len(bad)]) + bad + custom
    check_sections(module, 2)
    check_declarations("--types", module, None)
run(header, 2, b"", "--types", "extra")
print("Passed signature order, value types, result arity and payload boundary checks")

for part in ("import-module", "import-field", "custom-section-id"):
    source = (fixtures / f"utf8-{part}.wast").read_text()
    cases = source.split("(module binary")[1:]
    if len(cases) != 176:
        raise SystemExit(f"unexpected UTF-8 {part} case count {len(cases)}")
    for case in cases:
        data = module_bytes(case)
        if part.startswith("import-"):
            check_declarations("--imports", data, None)
        check_declarations("--module", data, None)
print("Passed 528 malformed UTF-8 import and custom section names from wg-1.0")


cases = (fixtures / "custom.wast").read_text().split("(module binary")[1:]
if len(cases) != 10:
    raise SystemExit(f"unexpected custom.wast case count {len(cases)}")
add_two = (
    b"(func (param i32 i32) (result i32))\n(func (type 0) (param i32 i32) (result i32))\n"
    b'(export "addTwo" (func 0))\n(code (local.get 0) (local.get 1) (i32.add) (end))\n'
)
for case, expected in zip(cases, [b"", b"", add_two] + [None] * 7):
    check_declarations("--module", module_bytes(case), expected)

# Only the bounded name is UTF-8. Missing bytes cannot come from the next section.
for name in (b"", b"\x80", b"\x02x", b"\x01\xff", b"\x80\x80\x80\x80\x10"):
    data = header + small_section(0, name) + types
    check_sections(data, 2)
    check_declarations("--module", data, None)
check_declarations("--module", header + small_section(0, b"\x81\x00x\xff\xfe") * 2, b"")
print("Passed custom section names, opaque contents and standard section order")

whole_output = (
    b'(func)\n(import "env" "f" (func (type 0)))\n(func (type 0))\n'
    b'(table 1 funcref)\n(memory 1)\ni32 i32.const 00\n'
    b'(export "f" (func 1))\n(start 1)\n(elem 0 (i32.const 00) 1)\n'
    b'(code (call 0) (end))\n(data 0 (i32.const 00) "Hi")\n'
)
check_declarations("--module", whole, whole_output)
run(whole, 0, b"", "--validate")
run(whole, 2, b"", "--validate", "extra")
check_declarations("--module", padded_whole, whole_output)
run(padded_whole, 0, b"", "--validate")
check_declarations(
    "--module", imported_context,
    b'(func)\n(import "" "" (func (type 0)))\n(import "" "" (table 1 funcref))\n'
    b'(import "" "" (memory 1))\n(import "" "" (global i32))\ni32 i32.const 00\n'
    b'(export "f" (func 0))\n(export "t" (table 0))\n(export "m" (memory 0))\n'
    b'(export "g" (global 1))\n(start 0)\n(elem 0 (global.get 0) 0)\n'
    b'(data 0 (global.get 0) "\\00\\ff")\n',
)
run(imported_context, 0, b"", "--validate")
for malformed in bad_sections:
    check_declarations("--module", malformed, None)
    run(malformed, 1, b"", "--validate")
for i in range(len(parts)):
    # Keep the outer framing intact. Neither a trailing byte nor a short
    # final entry may be repaired by borrowing from the next section.
    for payload in (parts[i][2:] + b"\x00", parts[i][2:-1]):
        damaged = parts.copy()
        damaged[i] = small_section(i + 1, payload)
        malformed = header + b"".join(damaged)
        check_declarations("--module", malformed, None)
        run(malformed, 1, b"", "--validate")
check_declarations("--module", whole + b"\x00\x01\x01", None)
run(whole + b"\x00\x01\x01", 1, b"", "--validate")
print("Passed whole-module decoding and rejection without partial output for all 11 sections")


check_declarations("--imports", header, b"")
check_declarations("--imports", header + custom + type_section, b"")
check_declarations("--imports", header + b"\x01\x00", None)
function = b"\x03env\x01f\x00\x02"
mixed = small_section(
    2,
    b"\x05" + function + function
    + b"\x00\x01t\x01\x70\x01\x01\x03"
    + b"\x00\x01m\x02\x00\x80\x80\x04"
    + b"\x05\x00\x22\x5c\xc3\xa9\x00\x03\x7e\x01"
)
check_declarations(
    "--imports",
    header + type_section + custom + mixed + custom + data_section,
    b'(import "env" "f" (func (type 2)))\n' * 2
    + b'(import "" "t" (table 1 3 funcref))\n'
    + b'(import "" "m" (memory 65536))\n'
    + b'(import "\\00\\22\\5c\\c3\\a9" "" (global (mut i64)))\n',
)
check_declarations("--imports", header + mixed, None)
check_declarations("--imports", header + type_section + mixed + b"\x03", None)
check_declarations("--imports", header + type_section + mixed + mixed, None)
check_declarations(
    "--imports",
    header + small_section(2, b"\x03\x00\x00\x01\x70\x00\x00\x00\x00\x02\x01\x00\x01"
                            b"\x04test\x04\xf0\x9f\x90\x8d\x03\x7f\x00"),
    b'(import "" "" (table 0 funcref))\n(import "" "" (memory 0 1))\n'
    b'(import "test" "\\f0\\9f\\90\\8d" (global i32))\n',
)
for bad in (
    b"",
    b"\x00\x00",
    b"\xff\xff\xff\xff\x0f",
    b"\x01\xff\xff\xff\xff\x0f",
    b"\x01\x00\x01",
    b"\x01\x00\x00",
    b"\x01\x00\x00\x04",
    b"\x01\x00\x00\x00\x03",  # Out of range for three declared types.
    b"\x01\x00\x00\x00\x80",
    b"\x01\x00\x00\x01\x6f\x00\x00",
    b"\x01\x00\x00\x01\x70\x01\x02\x01",
    b"\x01\x00\x00\x02\x01\x01",
    b"\x01\x00\x00\x02\x02\x00",
    b"\x01\x00\x00\x02\x01\x02\x01",
    b"\x01\x00\x00\x02\x00\x81\x80\x04",
    b"\x01\x00\x00\x02\x01\x00\x81\x80\x04",
    b"\x01\x00\x00\x03\x7b\x00",
    b"\x01\x00\x00\x03\x7f\x02",
    b"\x02" + function + b"\x00\x00\x00\x03",
):
    module = header + type_section + small_section(2, bad) + custom
    check_declarations("--types", module, expected_types)
    check_declarations("--imports", module, None)
run(header, 2, b"", "--imports", "extra")
print("Passed import names, descriptor tags, type indices, limits and payload boundaries")

# Section 3 and section 10 have equal vector lengths, with absence counting as zero.
counts = binary.split(";; Function section has non-zero count")[1].split(";; Type count can be zero")[0]
cases = counts.split("(module binary")[1:]
if len(cases) != 6:
    raise SystemExit(f"unexpected function/code case count {len(cases)}")
for case in cases:
    expected = None if "inconsistent lengths" in case else b""
    check_declarations("--functions", module_bytes(case), expected)
    check_declarations("--code", module_bytes(case), expected)
print("Passed 6 function/code count cases and 3 function type indices from wg-1.0")

check_declarations("--functions", header, b"")
check_declarations("--functions", header + type_section + mixed, b"")
# Distinct indices can refer to identical signatures.
table = bytes.fromhex("01 0b 03 600000 60017f00 600000")
decls = bytes.fromhex("03 05 04 02 01 00 01")
code = bytes.fromhex("0a 0d 04") + bytes.fromhex("02 00 0b") * 4
expected = (
    b"(func (type 2))\n(func (type 1) (param i32))\n"
    b"(func (type 0))\n(func (type 1) (param i32))\n"
)
check_declarations("--functions", header + table + mixed + custom + decls + custom + code, expected)
one = bytes.fromhex("03 02 01 00")
body = bytes.fromhex("0a 04 01 02 00 0b")
check_declarations("--functions", header + one + body, None)
check_declarations("--functions", header + table + one + body + b"\x0b", None)
check_declarations("--functions", header + type_section + one + body + body, None)
# Padded counts, type index, and body size. An i64.const provides the result.
padded = header + type_section + bytes.fromhex("03 04 8100 8200 0a 08 8100 8400 00 42 00 0b")
check_declarations("--functions", padded, b"(func (type 2) (result i64))\n")
check_declarations("--code", padded, b"(code (i64.const 00) (end))\n")
for bad in (
    b"", b"\x00\x00", b"\x01", b"\x01\x80", b"\x01\x03",
    b"\x01\xff\xff\xff\xff\x0f", b"\x01\x00\x00", b"\xff\xff\xff\xff\x0f",
    b"\x01\x80\x80\x80\x80\x80\x00", b"\x01\x80\x80\x80\x80\x10",
):
    module = header + table + bytes([3, len(bad)]) + bad + body
    check_declarations("--types", module, b"(func)\n(func (param i32))\n(func)\n")
    check_declarations("--functions", module, None)
    check_declarations("--code", module, None)
for bad in (
    b"", b"\x01", b"\x01\x00", b"\x01\x01\x0b", b"\x01\x03\x00\x0b",
    b"\x01\x80", b"\x01\x02\x00\x0b\x00", b"\x01\xff\xff\xff\xff\x0f",
):
    module = header + table + one + small_section(10, bad) + custom
    check_declarations("--functions", module, None)
    check_declarations("--code", module, None)
run(header, 2, b"", "--functions", "extra")
print("Passed local function order, repeated types, index bounds and code entry framing")


def code_module(*bodies, type_index=0):
    declarations = small_section(3, bytes([len(bodies)]) + bytes([type_index]) * len(bodies))
    entries = b"".join(bytes([len(item)]) + item for item in bodies)
    return header + table + declarations + small_section(10, bytes([len(bodies)]) + entries) + custom


# The same encoding can decode successfully and then fail stack validation.
underflow = code_module(bytes.fromhex("00 1a 0b"))
check_declarations("--code", underflow, b"(code (drop) (end))\n")
run(underflow, 1, b"", "--validate")
# Unreachable code can pop an unknown type at the current block's base.
# It still checks concrete operands and cannot see through a fresh block.
for ops, status in (
    ("00 1b 50 1a", 0),             # select with three unknown inputs, then i64.eqz
    ("00 41 00 50 1a", 1),          # a known i32 cannot satisfy i64.eqz
    ("00 02 40 1a 0b", 1),          # the inner block starts reachable
    ("00 02 40 00 1a 0b", 0),       # unreachable in the inner block permits drop
    ("00 02 7f 00 0b 50 1a", 1),    # end restores the declared i32 result
    ("00 02 7f 00 0b 45 1a", 0),
):
    run(code_module(bytes.fromhex(f"00 {ops} 0b")), status, b"", "--validate")
# Parameter 0 and a compressed group of 2^32-1 locals. Index 2^32-1 is i64.
for opcode, status in (("50", 0), ("45", 1)):  # i64.eqz, i32.eqz
    huge = bytes.fromhex(f"01 ffffffff0f 7e 20 ffffffff0f {opcode} 1a 0b")
    run(code_module(huge, type_index=1), status, b"", "--validate")


reserved = binary.split(";; call_indirect reserved", 1)[1].split(";; No more than 2^32 locals.", 1)[0]
cases = reserved.split("(module binary")[1:]
if len(cases) != 15:
    raise SystemExit(f"unexpected reserved byte case count {len(cases)}")
for case in cases:
    check_declarations("--code", module_bytes(case), None)

tables = binary.split(";; br_table target count can be zero", 1)[1].split("(module binary")[1:]
empty_table, too_few, too_many = tables
check_declarations(
    "--code", module_bytes(empty_table),
    b"(code (block) (i32.const 01) (if) (i32.const 01) (br_table 2) (end) (end) (end))\n",
)
# A zero count can use a padded u32. The default label is still required.
for count in ("00", "8000", "8080808000"):
    padded_table = code_module(bytes.fromhex(f"00 4100 0e {count} 00 0b"))
    check_declarations("--code", padded_table, b"(code (i32.const 00) (br_table 0) (end))\n")
    run(padded_table, 0, b"", "--validate")
for case in (too_few, too_many):
    check_declarations("--code", module_bytes(case), None)

local_cases = binary.split(";; No more than 2^32 locals.")[1].split(";; Function section has")[0]
too_many, zero_groups = local_cases.split("(module binary")[1:]
check_declarations("--code", module_bytes(too_many), None)
check_declarations(
    "--code", module_bytes(zero_groups), b"(code (local 0 i32) (local 0 i64) (local 2 f32) (end))\n",
)
check_declarations("--code", header, b"")
check_declarations("--code", header + type_section + mixed, b"")
check_declarations("--code", header + one + body, None)
check_declarations("--code", header + table + mixed + decls + code, b"(code (end))\n" * 4)
check_declarations(
    "--code", code_module(
        bytes.fromhex("8100 8100 7f 2000 228100 2101 0b"),
        bytes.fromhex("00 41 0b 41 ff7f 4101 1b 1a 01 0f 00 0b"), type_index=1,
    ),
    b"(code (local 1 i32) (local.get 0) (local.tee 1) (local.set 1) (end))\n"
    b"(code (i32.const 0b) (i32.const ff7f) (i32.const 01) (select) (drop) "
    b"(nop) (return) (unreachable) (end))\n",
)
check_declarations(
    "--code", code_module(bytes.fromhex("00 43 0b000080 1a 44 010000000000f87f 1a 0b")),
    b"(code (f32.const 0b000080) (drop) (f64.const 010000000000f87f) (drop) (end))\n",
)
# Only local indices are bounded by the current function. A padded type index
# in call_indirect still needs its own literal zero before the next opcode.
check_declarations(
    "--code", code_module(bytes.fromhex("01 01 7f 20 8080808000 11 8080808000 00 0b")),
    b"(code (local 1 i32) (local.get 0) (call_indirect (type 0)) (end))\n",
)
check_declarations(
    "--code", code_module(bytes.fromhex("00 23 0b 24 ffffffff0f 10 8001 11 8180808000 00 01 0b")),
    b"(code (global.get 11) (global.set 4294967295) (call 128) (call_indirect (type 1)) (nop) (end))\n",
)
# Both fields may be padded, and the next instruction starts after the offset.
check_declarations(
    "--code", code_module(bytes.fromhex("00 28 8200 8b00 3e 00 ffffffff0f 0b")),
    b"(code (i32.load align_log2=2 offset=11) (i64.store32 align_log2=0 offset=4294967295) (end))\n",
)
# Natural alignment and the presence of a memory are validation rules.
# The first 0x0b is the offset, the second is the end.
check_declarations(
    "--code", code_module(bytes.fromhex("00 2d ffffffff0f 0b 0b")),
    b"(code (i32.load8_u align_log2=4294967295 offset=11) (end))\n",
)
# A vector with the largest legal count must stay compressed.
check_declarations(
    "--code", code_module(bytes.fromhex("01 ffffffff0f 7c 20 feffffff0f 1a 0b")),
    b"(code (local 4294967295 f64) (local.get 4294967294) (drop) (end))\n",
)
# The parameter is part of the index space but is not in the local declaration vector.
check_declarations(
    "--code", code_module(bytes.fromhex("01 ffffffff0f 7c 20 ffffffff0f 1a 0b"), type_index=1),
    b"(code (local 4294967295 f64) (local.get 4294967295) (drop) (end))\n",
)
for bad in (
    "80 80", "01 00", "01 00 7b 0b", "01 00 80 0b", "01 8080808010 7f 0b",
    "02 ffffffff0f 7f 01 7e 0b", "00 01", "00 0b 0b", "00 0b 00", "00 ff 0b",
    "00 41 0b", "00 42 80", "00 43 00 00 00 0b", "00 44 00000000000000 0b",
    "00 20 00 0b", "01 01 7e 21 01 0b", "01 00 7f 22 00 0b", "00 20 8080808010 0b",
    "01 01 7f 20 808080808000 0b",  # local 0 exists, but its index exceeds five bytes
    "01 ffffffff0f 7f 20 ffffffff0f 0b", "00 bf",
    "00 28", "00 28 80", "00 36 02", "00 36 02 80", "00 28 00 0b", "00 3f", "00 40",
    "00 10 80", "00 11 00", "00 11 00 0b", "00 11 00 00", "00 23", "00 24 80",
    "00 10 8080808010 0b", "00 11 808080808000 00 0b", "00 23 8080808010 0b", "00 24 808080808000 0b",
    # Missing, invalid or post-1.0 block types, unclosed frames and misplaced else.
    "00 02", "00 03 7b 0b 0b", "00 04 00 0b 0b", "00 02 ff7f 0b 0b",
    "00 0240 0b", "00 0240 0340 0b 0b", "00 0440 05 0b", "00 05 0b",
    "00 0240 05 0b 0b", "00 0440 0340 05 0b 0b 0b", "00 0440 05 05 0b 0b",
    # Truncated or overflowing branch labels, counts and defaults.
    "00 0c 80", "00 0d 8080808010 0b", "00 0e", "00 0e 00 0b", "00 0e 01 00 80",
    "00 0e ffffffff0f 00 0b", "00 0e 8080808010 00 0b", "00 0e 01 8080808010 00 0b",
    "00 0e 00 808080808000 0b",
    # Sign extensions and saturating conversions came after WebAssembly 1.0.
    "00 c0 0b", "00 c4 0b", "00 fc 00 0b",
):
    check_declarations("--code", code_module(b"\x00\x0b", bytes.fromhex(bad)), None)
# A truncated constant cannot consume the next body's size or contents.
check_declarations("--code", code_module(b"\x00\x41\x80", b"\x00\x0b"), None)
# Operand stack typing belongs to the validator.
check_declarations("--code", code_module(b"\x00\x1a\x0b"), b"(code (drop) (end))\n")
addition = code_module(bytes.fromhex("00 4101 4102 6a 1a 0b"))
check_declarations("--functions", addition, b"(func (type 0))\n")
check_declarations("--code", addition, b"(code (i32.const 01) (i32.const 02) (i32.add) (drop) (end))\n")
block = code_module(bytes.fromhex("00 0240 0b 0b"))
check_declarations("--functions", block, b"(func (type 0))\n")
check_declarations("--code", block, b"(code (block) (end) (end))\n")
# Framing can skip a block with a type index, which came after Core 1.0.
indexed_block = code_module(bytes.fromhex("00 0200 0b 0b"))
check_declarations("--functions", indexed_block, b"(func (type 0))\n")
check_declarations("--code", indexed_block, None)
# Only the innermost if can accept an else. Closing it restores the outer if.
check_declarations(
    "--code", code_module(bytes.fromhex("00 047f 0440 05 0b 05 0340 0c00 0b 0b 0b")),
    b"(code (if (result i32)) (if) (else) (end) (else) (loop) (br 0) (end) (end) (end))\n",
)
# A label byte of 0x0b is data. The default comes after all counted targets.
check_declarations(
    "--code", code_module(bytes.fromhex("00 0d 8100 0e 8200 8000 0b ffffffff0f 01 0b")),
    b"(code (br_if 1) (br_table 0 11 4294967295) (nop) (end))\n",
)
run(header, 2, b"", "--code", "extra")
print("Passed compressed locals, local indices, instruction immediates and exact body boundaries")

# A local declaration and an import each occupy the sole 1.0 slot for that kind.
for mode, section_id, element, imported, other, output in resources:
    entry = element + b"\x01\x00\x01"
    defined = resource_section(section_id, element)
    check_declarations(mode, header, b"")
    check_declarations(mode, header + custom + defined + custom, output)
    check_declarations(mode, header + small_section(section_id, b"\x81\x00" + entry), output)
    check_declarations(mode, header + small_section(2, b"\x01" + other) + defined, output)
    with_import = header + small_section(2, b"\x01" + imported)
    check_declarations(mode, with_import + small_section(section_id, b"\x00"), b"")
    check_declarations(mode, with_import + defined, None)
    check_declarations(mode, header + small_section(2, b"\x02" + imported * 2), None)
    check_declarations(mode, header + defined + data_section + b"\x00", None)
    for bad in (
        b"", b"\x00\x00", b"\x01", b"\x01" + entry + b"\x00", b"\x02" + entry * 2,
        b"\xff\xff\xff\xff\x0f", b"\x01" + element + b"\x02\x00",
        b"\x01" + element + b"\x00\x80", b"\x01" + element + b"\x01\x02",
        b"\x01" + element + b"\x01\x02\x01",
    ):
        module = header + small_section(section_id, bad) + custom
        check_sections(module, 2)
        check_declarations(mode, module, None)
    run(header, 2, b"", mode, "extra")

check_declarations("--tables", header + bytes.fromhex("04 04 01 6f 00 00"), None)
check_declarations("--tables", header + bytes.fromhex("04 08 01 70 00 ff ff ff ff 0f"),
                   b"(table 4294967295 funcref)\n")
check_declarations("--memories", header + bytes.fromhex("05 05 01 00 80 80 04"), b"(memory 65536)\n")
check_declarations("--memories", header + bytes.fromhex("05 05 01 00 81 80 04"), None)
check_declarations("--memories", header + bytes.fromhex("05 06 01 01 00 81 80 04"), None)
print("Passed table and memory declarations, limits and import conflicts")

check_declarations("--globals", header, b"")
check_declarations(
    "--globals", header + custom + small_section(6, constants) + data_section,
    b"i32 i32.const ff7f\n(mut i64) i64.const 00\n"
    b"f32 f32.const 0b000080\n(mut f64) f64.const 010000000000f87f\n",
)
# Check the stored bits as well as the decoded bytes, including a NaN payload.
exports = small_section(7, bytes.fromhex("04 01610300 01620301 01630302 01640303"))
run(header + small_section(6, constants) + exports, 0,
    b"4294967295\n0\n%d\n%d\n" % (0x8000000B, 0x7FF8000000000001),
    "--get", "a", "--get", "b", "--get", "c", "--get", "d")
check_declarations("--globals", global_get, b"(mut i64) global.get 1\n")
for data in bad_globals:
    check_declarations("--globals", data, None)


def check_integer_constant(module, instruction, valid):
    name = b"i32" if instruction[0] == 0x41 else b"i64"
    text = name + b".const " + instruction[1:].hex().encode()
    check_declarations("--globals", module, name + b" " + text + b"\n" if valid else None)
    code = code_module(b"\x00" + instruction + b"\x1a\x0b")
    check_declarations("--code", code, b"(code (" + text + b") (drop) (end))\n" if valid else None)


# The pinned signed cases each contain one immutable global. Reuse its exact
# constant instruction in a function, with a drop to give the body type [] -> [].
signed_counts = []
for section in leb128.split(";; Signed ")[1:]:
    cases = section.split(";; Unsigned ")[0]
    valid = "(assert_malformed" not in cases
    modules = cases.split("(module binary")[1:]
    signed_counts.append(len(modules))
    for case in modules:
        module = module_bytes(case)
        check_integer_constant(module, module[len(header) + 5:-1], valid)
if signed_counts != [8, 4, 8]:
    raise SystemExit(f"unexpected signed case counts {signed_counts}")
print(f"Passed {sum(signed_counts)} signed constants from binary-leb128.wast in globals and code")

for tag, opcode, size, bound in ((127, 65, 5, 8), (126, 66, 10, 1)):
    for last in range(256):
        encoded = b"\x80" * (size - 1) + bytes([last])
        instruction = bytes([opcode]) + encoded
        initializer = bytes([1, tag, 0]) + instruction + b"\x0b"
        valid = last < bound or 128 - bound <= last < 128
        module = header + small_section(6, initializer)
        check_integer_constant(module, instruction, valid)
        if valid:
            bits = last << (7 * (size - 1))
            width = 32 if tag == 127 else 64
            run(module + small_section(7, b"\x01\x01g\x03\x00"), 0, b"%d\n" % (bits % (1 << width)), "--get", "g")
run(header, 2, b"", "--globals", "extra")
print("Passed global initializers, signed LEB128 boundaries and imported global references")

check_declarations("--exports", header, b"")
check_declarations("--exports", header + custom + small_section(7, b"\x00"), b"")
imported = header + type_section + mixed
reexports = small_section(7, b"\x04\x01f\x00\x01\x01t\x01\x00\x01m\x02\x00\x01g\x03\x00")
check_declarations(
    "--exports", imported + reexports,
    b'(export "f" (func 1))\n(export "t" (table 0))\n'
    b'(export "m" (memory 0))\n(export "g" (global 0))\n',
)
# Two imported functions and one imported global precede their local definitions.
prefix = imported + one + small_section(6, constants) + custom
local_exports = small_section(7, b"\x02\x01g\x03\x04\x01f\x00\x02")
check_declarations(
    "--exports", prefix + local_exports + custom + body,
    b'(export "g" (global 4))\n(export "f" (func 2))\n',
)
for kind, limit in enumerate((3, 1, 1, 5)):
    bad = small_section(7, bytes([1, 0, kind, limit]))
    check_declarations("--exports", prefix + bad + body, None)
    check_declarations("--exports", header + small_section(7, bytes([1, 0, kind, 0])), None)

locals_only = header + bytes.fromhex("04 04 01 70 00 00 05 03 01 00 01")
# Names may alias a target. Compare exact UTF-8 bytes, including embedded zeros.
aliases = small_section(
    7, b"\x04\x00\x01\x00\x02\xc3\xa9\x02\x00\x03e\xcc\x81\x02\x00\x03\x00\x22\x5c\x02\x00",
)
check_declarations(
    "--exports", locals_only + aliases,
    b'(export "" (table 0))\n(export "\\c3\\a9" (memory 0))\n'
    b'(export "e\\cc\\81" (memory 0))\n(export "\\00\\22\\5c" (memory 0))\n',
)
for name, status in name_cases:
    entry = bytes([1, len(name)]) + name + b"\x02\x00"
    run(locals_only + small_section(7, entry), status, b"", "--validate")
for bad in (
    "", "00 00", "01", "01 02 61", "01 02 c080 0200", "01 01 ff 0200",
    "01 00", "01 00 02", "01 00 0280", "01 00 0400", "01 00 02 ffffffff0f",
    "01 00 0200 00",  # Trailing byte after a complete export.
    "02 00 0100 00 0100",  # Duplicate empty name.
    "03 0161 0100 0162 0200 810061 0200",  # Same name across kinds, different length encoding.
):
    check_declarations("--exports", locals_only + small_section(7, bytes.fromhex(bad)) + custom, None)
for bad in (
    imported + one,  # Check declarations even without exports.
    prefix + local_exports,  # Correct indices but no matching code section.
    imported + small_section(5, b"\x01\x00\x00") + reexports,  # Second memory.
    header + mixed + reexports,  # Missing function types.
    imported + small_section(6, b"\x01\x7f\x00\x0b") + reexports,
    imported + reexports + reexports,
    imported + reexports + b"\x0b",
):
    check_declarations("--exports", bad, None)
run(header, 2, b"", "--exports", "extra")
print("Passed export names, aliases, declaration checks and all four index spaces")


# Every other script in the pinned archive contains at least one binary case.
remaining_scripts = {path.stem for path in fixtures.glob("*.wast")} - {"token", "utf8-invalid-encoding"}
validation_counts = {0: 0, 1: 0}
instance_counts = {0: 0, 1: 0, 3: 0}
linked_counts = {0: 0, 1: 0, 3: 0}

output = Path(sys.argv[1]).parent


def helper_module(name, text):
    source = output / f"{name}.wast"
    source.write_text(text)
    subprocess.run([sys.argv[3], source, "-o", output / f"{name}.json"], check=True, timeout=10)
    return output / f"{name}.0.wasm"


# The Coq lookup example uses these same three binaries. Re-exporting
# through b must preserve a's addresses and leave the first copy alone.
origin_path, relay_path = output / "origin.wasm", output / "relay.wasm"
origin_path.write_bytes(origin)
relay_path.write_bytes(relay)
copies = ["--link", "d", str(origin_path), "--link", "a", str(origin_path), "--link", "b", str(relay_path)]
read_copies = ["--invoke-from", "d", "f", "--invoke-from", "a", "f"]
run(indirect_writer, 0, b"42\n0\n42\n", *copies, "--invoke", "f", *read_copies)
for missing in missing_imports:
    run(missing, 0, b"0\n0\n", *copies, "--expect-link-failure", *read_copies)

# The specification suite's environment is an ordinary Wasm provider.
# No host I/O is needed to exercise the signatures of the print functions.
spectest = helper_module("spectest", """(module
  (func (export "print"))
  (func (export "print_i32") (param i32))
  (func (export "print_i64") (param i64))
  (func (export "print_f32") (param f32))
  (func (export "print_f64") (param f64))
  (func (export "print_i32_f32") (param i32 f32))
  (func (export "print_f64_f64") (param f64 f64))
  (global (export "global_i32") i32 (i32.const 666))
  (global (export "global_i64") i64 (i64.const 666))
  (global (export "global_f32") f32 (f32.const 666.6))
  (global (export "global_f64") f64 (f64.const 666.6))
  (table (export "table") 10 20 funcref)
  (memory (export "memory") 1 2)
)""")
spectest_link = ["--link", "spectest", str(spectest)]


def script_modules(name, text=None, invoke=None):
    official = text is None
    if official:
        remaining_scripts.remove(name)
    source = fixtures / f"{name}.wast"
    if name in ("elem", "data"):
        # Current WABT reads the 1.0 target name as a segment name.
        kind, target = ("table", "$t") if name == "elem" else ("memory", "$m")
        original = f"({name} {target} "
        text = source.read_text()
        if text.count(original) != 4:
            raise SystemExit(f"unexpected {kind} references in {name}.wast")
        text = text.replace(original, f"({name} ({kind} {target}) ")
    if name in ("f32", "f64", "conversions", "float_exprs", "float_misc"):
        # Express the old NaN assertions in WABT's current WAST grammar.
        def nan_assertion(match):
            kind, action, field = match.groups()
            tag = name if name in ("f32", "f64") else field[:3]
            if field == "no_fold_promote_demote":
                tag = "f32"
            return f"(assert_return {action} ({tag}.const nan:{kind}))"

        text = re.sub(
            r'^\(assert_return_(canonical|arithmetic)_nan (\(invoke "([^"]+)" .*\))\)$',
            nan_assertion, source.read_text(), flags=re.MULTILINE,
        )
    if text is not None:
        source = output / source.name
        source.write_text(text)
    script = output / f"{name}.json"
    subprocess.run([sys.argv[3], source, "-o", script], check=True, timeout=10)
    commands = json.loads(script.read_text())["commands"]
    modules = []
    returned = trapped = exhausted = 0
    active = None
    named = {}
    links = []
    active_links = []
    last = None
    # In these scripts each registration immediately follows its definition.
    registrations = {}
    for previous, entry in zip(commands, commands[1:]):
        if entry["type"] == "register":
            if previous["type"] != "module" or entry.get("name", previous.get("name")) != previous.get("name"):
                raise SystemExit(f"unexpected registration in {name}.wast {entry}")
            registrations[previous["filename"]] = entry["as"]
    calls = []
    results = bytearray()

    def check_calls():
        if calls:
            run(active, 0, bytes(results), *active_links, *calls)
            calls.clear()
            results.clear()

    def replay_update(action, line):
        # A fresh process replays module initializers. Replay the two mutating
        # functions in linking.wast as initializers too, in script order.
        field = action["field"]
        provider = named[action["module"]]
        result, drop = ("(result i32)", "drop") if field == "grow" else ("", "")
        value = action["args"][0]["value"]
        label = f"replay-{line}"
        path = helper_module(label, f"""(module
          (import "{provider}" "{field}" (func $update (param i32) {result}))
          (func $start i32.const {value} call $update {drop})
          (start $start))""")
        links.extend(["--link", label, str(path)])

    for command in commands:
        if "action" in command:
            if not invoke or active is None:
                raise SystemExit(f"unhandled action in {name}.wast {command}")
            action = command["action"]
            expected = command.get("expected", [])
            if "\0" in action["field"]:
                # Linux argv cannot carry this name. Import the original function
                # by its full UTF-8 bytes and call it through an ASCII alias.
                field = "".join(f"\\{b:02x}" for b in action["field"].encode())
                alias = helper_module("alias", f'''(module
                    (import "names" "{field}" (func (result i32)))
                    (export "alias" (func 0)))''')
                run(alias.read_bytes(), 0, (expected[0]["value"] + "\n").encode(),
                    "--link", "names", str(active_path), "--invoke", "alias")
                returned += 1
                continue
            target = action.get("module")
            call = ["--" + action["type"]]
            if target and target != last and name != "exports":
                call = [call[0] + "-from", named[target]]
            call.append(action["field"])
            call.extend(arg["value"] for arg in action.get("args", []))
            if target and name == "exports":
                # These named actions are independent reads.
                run(named[target], 0, (expected[0]["value"] + "\n").encode(), *call)
                returned += 1
                continue
            if command["type"] in ("assert_trap", "assert_exhaustion"):
                # The CLI stops on a fault. In these scripts the failing calls
                # leave no changes needed later, so replay the successful prefix.
                status = 3 if command["type"] == "assert_trap" else 4
                run(active, status, b"", *active_links, *calls, *call)
                trapped += status == 3
                exhausted += status == 4
            elif command["type"] in ("assert_return", "action"):
                calls.extend(call)
                if name == "linking" and action["field"] in ("grow", "set_mut"):
                    replay_update(action, command["line"])
                returned += command["type"] == "assert_return"
                if expected:
                    value = expected[0]["value"]
                    if value in ("nan:arithmetic", "nan:canonical"):
                        # The interpreter chooses positive canonical NaNs for both.
                        bits = {"f32": 0x7fc00000, "f64": 0x7ff8000000000000}
                        value = str(bits[expected[0]["type"]])
                    results.extend((value + "\n").encode())
            else:
                raise SystemExit(f"unrecognized {name}.wast action {command}")
            continue
        if command["type"] == "register":
            continue
        path = output / command["filename"]
        case, data = command["type"], path.read_bytes()
        modules.append((case, data))
        if path.suffix == ".wat" and case == "assert_malformed":
            continue
        if path.suffix != ".wasm":
            raise SystemExit(f"unexpected fixture in {name}.wast {command}")
        # A valid binary can still fail when linking imports or running the start function.
        if case in ("module", "assert_unlinkable", "assert_uninstantiable"):
            status = 0
        elif case in ("assert_invalid", "assert_malformed"):
            status = 1
        else:
            raise SystemExit(f"unrecognized {name}.wast assertion {case}")
        run(data, status, b"", "--validate")
        validation_counts[status] += 1
        if status != 0:
            continue
        imports = subprocess.check_output([sys.argv[1], "--imports"], input=data, timeout=5)
        providers = [*spectest_link, *links] if imports else []
        if official:
            status = {"module": 0, "assert_unlinkable": 1, "assert_uninstantiable": 3}[case]
            run(data, status, b"", *providers, "--instantiate")
            counts = linked_counts if imports else instance_counts
            counts[status] += 1
        if case == "module":
            check_calls()
            active, active_path, last = data, path, command.get("name")
            active_links = providers
            if path.name in registrations or name in ("elem", "linking"):
                label = registrations.get(path.name, path.name)
                if last:
                    named[last] = label
                links.extend(["--link", label, str(path)])
            elif last:
                named[last] = data
        elif name == "linking":
            # Observe the provider in the process that attempted instantiation.
            # Segment failure must leave it untouched. A start trap keeps writes.
            check_calls()
            active, last = data, None
            mode = "--expect-start-trap" if case == "assert_uninstantiable" else "--expect-link-failure"
            active_links = [*providers, mode]
    check_calls()
    if invoke:
        counts = returned, trapped, exhausted
        if counts != (invoke if len(invoke) == 3 else (*invoke, 0)):
            raise SystemExit(f"unexpected {name}.wast results {counts}")
        print(f"Matched {returned} returns, {trapped} traps and {exhausted} limits from {name}.wast")
    return modules


# Each first module exports one function per operation, with one or two local.get
# operands. Use the complete script for each implemented numeric family.
operations = set()
for name in ("i32", "i64", "f32", "f64", "f32_bitwise", "f64_bitwise", "f32_cmp", "f64_cmp", "conversions"):
    source = (fixtures / f"{name}.wast").read_text().split("\n)", 1)[0] + "\n)"
    if name in ("i32", "i64"):
        case, data = script_modules(name, invoke=(350, 9))[0]
        # -7 / 2 truncates to -3. Shifting by one after masking rounds down to -4.
        width = int(name[1:])
        modulus = 1 << width
        negative_seven = str(modulus - 7)
        minimum, minus_one = str(modulus // 2), str(modulus - 1)
        calls = [
            "--invoke", "div_s", negative_seven, "2",
            "--invoke", "shr_s", negative_seven, str(width + 1),
            "--invoke", "rem_s", minimum, minus_one,
        ]
        run(data, 0, f"{modulus - 3}\n{modulus - 4}\n0\n".encode(), *calls)
        # MIN % -1 succeeds, but a subsequent MIN / -1 discards all results.
        run(data, 3, b"", *calls, "--invoke", "div_s", minimum, minus_one)
        run(data, 1, b"", "--invoke", "missing")
        run(data, 1, b"", "--invoke", "add", "1")
        run(data, 1, b"", "--invoke", "add", "1", "2", "3")
        run(data, 2, b"", "--invoke", "add", "bad", "1")
        if name == "i32":
            run(data, 1, b"", "--invoke", "add", "4294967296", "0")
    elif name in ("f32", "f64"):
        case, data = script_modules(name, invoke=(2500, 0))[0]
        # Check canonical and noncanonical inputs, including signaling NaNs.
        canonical, sign = (0x7FC00000, 1 << 31) if name == "f32" else (0x7FF8000000000000, 1 << 63)
        for bits in (canonical, sign | canonical, canonical + 1, canonical - 1):
            run(data, 0, b"%d\n%d\n" % (canonical, canonical),
                "--invoke", "sqrt", str(bits), "--invoke", "add", "0", str(bits))
    elif name.endswith(("_cmp", "_bitwise")):
        returns = 2400 if name.endswith("_cmp") else 360
        case, data = script_modules(name, invoke=(returns, 0))[0]
        if name == "f32_bitwise":
            run(data, 1, b"", "--invoke", "abs", "4294967296")
    else:
        case, data = script_modules(name, invoke=(342, 67))[0]
        # Both ends of the open interval (-2147483649, -2147483648)
        # have an adjacent f64 that truncates to the minimum signed i32.
        trunc = ["--invoke", "i32.trunc_f64_s"]
        run(data, 0, b"2147483648\n2147483648\n",
            *trunc, str(0xc1e0000000000001), *trunc, str(0xc1e00000001fffff))
        run(data, 3, b"", *trunc, str(0xc1e0000000200000))
        # Signed i32 truncation of -1 must succeed for both input formats.
        run(data, 0, b"4294967295\n4294967295\n",
            "--invoke", "i32.trunc_f32_s", str(0xbf800000),
            "--invoke", "i32.trunc_f64_s", str(0xbff0000000000000))
        # Both signed i64 conversions accept 2^31. WasmCert v1.0 uses
        # the i32 upper bound here. Core permits values up to 2^63 - 1.
        for fmt, first, last, limit in (
            ("f32", 0x4f000000, 0x5effffff, 0x5f000000),
            ("f64", 0x41e0000000000000, 0x43dfffffffffffff, 0x43e0000000000000),
        ):
            run(data, 3, b"", "--invoke", f"i32.trunc_{fmt}_s", str(first))
            trunc = ["--invoke", f"i64.trunc_{fmt}_s"]
            step = 1 << (39 if fmt == "f32" else 10)
            run(data, 0, b"2147483648\n%d\n" % ((1 << 63) - step),
                *trunc, str(first), *trunc, str(last))
            run(data, 3, b"", *trunc, str(limit))
    operators = re.findall(r"\(([if]\d+\.\w+) \(local\.get \$x\)( \(local\.get \$y\))?\)", source)
    if case != "module" or len(operators) != source.count("(func "):
        raise SystemExit(f"unexpected numeric functions in {name}.wast")
    expected = []
    for operator, binary_op in operators:
        operations.add(operator)
        args = "(local.get 0) (local.get 1)" if binary_op else "(local.get 0)"
        expected.append(f"(code {args} ({operator}) (end))\n")
    check_declarations("--code", data, "".join(expected).encode())
if len(operations) != 123:
    raise SystemExit(f"unexpected numeric operator count {len(operations)}")
print("Passed all 123 numeric operators without immediates from the WebAssembly 1.0 modules")

# Exercise stack composition and all three integer conversions in one export.
program = """(module
  (func (export "pick") (param i32) (result i64)
    nop i32.const 5 drop
    i32.const -1 i32.const -2 local.get 0 select i64.extend_i32_s
    i64.const -1 i32.wrap_i64 i64.extend_i32_u i64.add)
  (func (export "raw") (param i64) (result i64)
    local.get 0 f64.reinterpret_i64 i64.reinterpret_f64)
  (func (export "sign") (result i32)
    f32.const -0 i32.reinterpret_f32 f32.reinterpret_i32 i32.reinterpret_f32)
  (func (export "discard")
    nop i64.const -1 i64.const 2 i32.const 0 select drop)
  (func (export "locals") (param $x i32) (result i32) (local $saved i32)
    local.get $saved local.get $x local.set $saved
    i32.const 1 local.set $x i32.const 2 local.tee $x
    local.get $saved i32.add local.get $x i32.add i32.add)
  (func (export "divide") (result i32)
    i32.const 7 i32.const 0 i32.div_u i32.const 1 i32.add)
  (func (export "trap") (result i32) unreachable)
  (func (export "block") (result i32) block (result i32) i32.const 1 end)
  (func (export "forever") (loop br 0))
  (func (export "early") (result i32) i32.const 7 return unreachable)
  (func $choose (export "choose") (param i32) (result i32)
    i32.const 99 i32.const 7 local.get 0 br_if 0
    i32.const 1 i32.add br 0 unreachable)
  (func (export "choose64") (param i32) (result i64) (local $saved i64)
    i32.const 99
    i64.const -9223372036854775808 local.tee $saved
    i64.const 3 local.get 0 select local.get $saved i64.sub
    local.get 0 br_table 0 0 unreachable)
  (func (export "resume") (param i32) (result i32)
    i32.const 10 local.get 0 call $choose i32.add local.get 0 i32.add)
  (type $walk (func (param i64 i32) (result i64)))
  (table 3 funcref)
  (elem (i32.const 0) $walk $choose)
  (func $walk (export "walk") (type $walk)
    local.get 1 if (result i64)
      i64.const 1 local.get 0 local.get 1 i32.const 1 i32.sub
      i32.const 0 call_indirect (type $walk) i64.add
    else
      local.get 0
    end)
  (func (export "dispatch") (param i32) (result i64)
    i64.const 4294967296 i32.const 2 local.get 0 call_indirect (type $walk))
  (func $deep (export "deep") (param i32 i32) (result i64)
    local.get 0 if (result i64)
      local.get 0 i32.const 1 i32.sub local.get 1 call $deep
    else
      i64.const 0 i32.const 0 local.get 1 call_indirect (type $walk)
    end)
  (func (export "table-exit") (param i32) (result i32)
    i64.const -1 i32.const 7 local.get 0 br_table 0 0 0 unreachable)
  (func (export "arms") (param i32) (result i32)
    i32.const 10
    local.get 0 if (result i32)
      i32.const 0 if (result i32) unreachable else i32.const 7 end
    else
      block (result i32)
        i64.const -1 i32.const 8 br 0
        if unreachable else unreachable end
      end
    end
    i32.add)
  (func (export "repeat") loop br 0 end)
  (func $route (param $again i32) (param $slot i32) (result i32)
    block $exit (result i32)
      loop $retry
        i32.const 99
        local.get $again i32.const 0 local.set $again br_if $retry
        i32.const 7 local.get $slot br_table $exit 2
      end
      unreachable
    end
    i32.const 1 i32.add)
  (func (export "route") (param i32) (result i32)
    i32.const 10 i32.const 1 local.get 0 call $route i32.add)
  ;; A failed conversion must still trap with another operand on the stack.
  (func (export "trunc") (param f32) (result i32)
    i32.const 0 local.get 0 i32.trunc_f32_s i32.add))
"""
[(case, composition)] = script_modules("composition", program)
run(composition, 0, b"4294967294\n", "--invoke", "pick", "1")
run(composition, 0, b"4294967293\n", "--invoke", "pick", "0")
payload = str(0xfff0000000000001)
run(composition, 0, (payload + "\n2147483648\n").encode(), "--invoke", "raw", payload, "--invoke", "sign")
check_fuel(composition, 5, b"2147483648\n", "--invoke", "sign")
check_fuel(composition, 7, b"", "--invoke", "discard")
# The zero, saved input and both copies of the final parameter add up to 42.
check_fuel(composition, 13, b"42\n", "--invoke", "locals", "38")
# Division traps on the third step, before the addition or implicit end.
run(composition, 4, b"", "--fuel", "2", "--invoke", "divide")
run(composition, 3, b"", "--fuel", "3", "--invoke", "divide")
run(composition, 3, b"", "--invoke", "trap")
run(composition, 0, b"1\n", "--invoke", "block")
run(composition, 4, b"", "--invoke", "forever")
run(composition, 0, b"7\n", "--invoke", "early")
# Both branches discard 99 and carry 7. Only the block exit adds 1.
# The function target returns directly to the caller's pending addition.
check_fuel(composition, 25, b"18\n", "--invoke", "route", "0")
check_fuel(composition, 22, b"17\n", "--invoke", "route", "4294967295")
# Nested delimiters in a skipped arm must not intercept the outer jump.
check_fuel(composition, 11, b"17\n", "--invoke", "arms", "1")
check_fuel(composition, 11, b"18\n", "--invoke", "arms", "0")
run(composition, 4, b"", "--fuel", "4096", "--invoke", "repeat")
run(composition, 0, b"0\n", "--invoke", "trunc", "0")
run(composition, 3, b"", "--invoke", "trunc", str(0x7fc00000))
run(composition + b"\x00\x01\x01", 1, b"", "--invoke", "pick", "1")
run(composition, 2, b"", "--invoke")

# The early return executes a constant, return and completion. Skipped code is free.
check_fuel(composition, 3, b"7\n", "--invoke", "early")
# A taken branch drops the extra operand and still charges the implicit end.
check_fuel(composition, 5, b"7\n", "--invoke", "choose", "1")
check_fuel(composition, 8, b"8\n", "--invoke", "choose", "0")
# Both branch targets discard the lower i32. Selecting 3 exercises
# wraparound when subtracting the minimum signed i64.
check_fuel(composition, 11, b"9223372036854775811\n", "--invoke", "choose64", "0")
check_fuel(composition, 11, b"0\n", "--invoke", "choose64", "4294967295")
# The caller resumes with 10 below the result and its parameter intact.
check_fuel(composition, 12, b"19\n", "--invoke", "resume", "2")
check_fuel(composition, 15, b"18\n", "--invoke", "resume", "0")
# The base case costs five steps. Each suspended frame adds thirteen,
# preserving a 64-bit argument and the operand below both arguments.
check_fuel(composition, 5 + 2 * 13 + 5, b"4294967298\n", "--invoke", "dispatch", "0")
# The indirect recursive call starts with three steps already spent.
check_fuel(composition, 3 + 5 + 2 * 13 + 5, b"7\n4294967298\n", "--invoke", "early", "--invoke", "dispatch", "0")
check_fuel(composition, 1023 * 13 + 5, b"4294968319\n", "--invoke", "walk", "4294967296", "1023")
run(composition, 4, b"", "--fuel", "20000", "--invoke", "walk", "0", "1024")
# With 1,023 suspended callers, only a resolved target reaches the depth check.
# Each descent costs seven steps. The sixth base-case step performs dispatch.
dispatch_cost = 1023 * 7 + 6
run(composition, 4, b"", "--fuel", "20000", "--invoke", "deep", "1023", "0")
for slot in ("1", "2", "3"):  # Wrong signature, empty entry, outside the table.
    run(composition, 4, b"", "--fuel", "3", "--invoke", "dispatch", slot)
    run(composition, 3, b"", "--fuel", "4", "--invoke", "dispatch", slot)
    run(composition, 4, b"", "--fuel", str(dispatch_cost - 1), "--invoke", "deep", "1023", slot)
    run(composition, 3, b"", "--fuel", str(dispatch_cost), "--invoke", "deep", "1023", slot)
# Cross the scalar and vector signature comparison thresholds. A later
# segment replaces slot 1 with a function differing at just one parameter.
signatures = [(n, n - 1) for n in (3, 4, 7, 8, 9, 255, 256, 263, 264)]
signatures.extend((263, i) for i in (0, 127, 128, 175, 207, 255, 256))
for size, position in signatures:
    params = ["i32"] * size
    params[position] = "i64"
    dispatch = helper_module("signatures", f"""(module
      (type $expected (func (param {"i32 " * size}) (result i32)))
      (func $ok (type $expected) i32.const 42)
      (func $wrong (param {" ".join(params)}) (result i32) i32.const 7)
      (table 2 funcref)
      (elem (i32.const 0) $ok $ok)
      (elem (i32.const 1) $wrong)
      (func (export "dispatch") (param i32) (result i32)
        {"i32.const 0 " * size}local.get 0 call_indirect (type $expected)))""").read_bytes()
    run(dispatch, 0, b"42\n", "--invoke", "dispatch", "0")
    run(dispatch, 3, b"", "--invoke", "dispatch", "1")
for selector in ("1", "4294967295"):
    check_fuel(composition, 5, b"7\n", "--invoke", "table-exit", selector)
check_fuel(composition, 6, b"7\n7\n", "--invoke", "early", "--invoke", "early")
run(composition, 0, b"", "--fuel", "0", "--instantiate")
run(composition, 4, b"", "--fuel", "0", "--invoke", "trap")
run(composition, 3, b"", "--fuel", "1", "--invoke", "trap")
run(composition, 4, b"", "--fuel", "10", "--invoke", "forever")
run(composition, 0, b"7\n", "--fuel", "18446744073709551615", "--invoke", "early")
run(composition, 2, b"", "--usage")
run(composition, 2, b"", "--usage", "--usage", "--instantiate")
run(composition, 2, b"", "--usage", "--validate")
run(composition, 3, b"", "--usage", "--invoke", "trap")
run(composition, 1, b"", "--usage", "--invoke", "unknown")
for option in ("--fuel", "--memory-pages"):
    for limit in ("", "-1", "abc", "18446744073709551616"):
        run(composition, 2, b"", option, limit, "--instantiate")
    run(composition, 2, b"", option)
    run(composition, 2, b"", option, "0", option, "1", "--instantiate")
    run(composition, 2, b"", option, "1", "--validate")


# An argument is a raw bit pattern. Test the same word against all four
# parameter types, even when the guest immediately returns it unchanged.
for tag in ("i32", "f32", "i64", "f64"):
    identity = helper_module(f"argument_{tag}", f"""(module
      (func (export "id") (param {tag}) (result {tag}) local.get 0))""").read_bytes()
    top = 2 ** int(tag[1:]) - 1
    run(identity, 0, f"{top}\n".encode(), "--invoke", "id", str(top))
    run(identity, 1, b"", "--invoke", "id")
    run(identity, 1, b"", "--invoke", "id", "0", "0")
    if top == 2**32 - 1:
        run(identity, 1, b"", "--invoke", "id", str(top + 1))

# The first group in align.wast uses every load and store at its natural alignment.
source = (fixtures / "align.wast").read_text().split("(assert_malformed", 1)[0]
modules = script_modules("align", invoke=(47, 1))[:23]
accesses = re.findall(r"\(([if]\d+\.\w+) align=(\d+)", source)
if len(modules) != 23 or len(accesses) != 23 or len({op for op, _ in accesses}) != 23:
    raise SystemExit("unexpected load and store cases in align.wast")
ones = {"i32": "01", "i64": "01", "f32": "0000803f", "f64": "000000000000f03f"}
for (case, data), (op, alignment) in zip(modules, accesses):
    if case != "module":
        raise SystemExit(f"unexpected align.wast assertion {case}")
    access = f"({op} align_log2={int(alignment).bit_length() - 1} offset=0)"
    if ".store" in op:
        value_type = op[:3]
        access = f"({value_type}.const {ones[value_type]}) {access}"
        # Narrow i64 stores still consume an i64. Changing just the
        # constant's type must leave a decodable but ill-typed body.
        if value_type == "i64":
            wrong = data.replace(b"\x42\x01", b"\x41\x01", 1)
            changed = access.replace("i64.const", "i32.const")
            check_declarations("--code", wrong, f"(code (i32.const 00) {changed} (end))\n".encode())
            run(wrong, 1, b"", "--validate")
    else:
        access += " (drop)"
    check_declarations("--code", data, f"(code (i32.const 00) {access} (end))\n".encode())

# The last two bodies decode even though their result types are invalid.
modules = script_modules("memory_size", invoke=(36, 0))
if [case for case, _ in modules] != ["module"] * 4 + ["assert_invalid"] * 2:
    raise SystemExit("unexpected memory_size.wast cases")
for case, data in modules:
    expected = b"(code (memory.size) (end))\n"
    if case == "module":
        expected += b"(code (local.get 0) (memory.grow) (drop) (end))\n"
    check_declarations("--code", data, expected)
print("Passed all 25 memory instructions from align.wast and memory_size.wast")
script_modules("address", invoke=(206, 32))
script_modules("memory", invoke=(45, 0))

# Each invocation starts from the same data segments. Exercise growth and
# overlapping writes inside a single invocation, including the last byte of 4 GiB.
linear = """(module
  (type $write (func (param i32)))
  (type $callback (func (param i32) (result i32)))
  (table (export "table") 2 funcref)
  (elem (i32.const 0) $old)
  (elem (i32.const 0) $new)
  (memory (export "mem") 1 65536)
  (data (i32.const 0) "\\01\\02\\aa\\bb")
  (data (i32.const 1) "\\02\\03\\04")
  (data (i32.const 1) "\\ff")
  (global $count (export "current") (mut i32) (i32.const -1))
  (func $bump (export "bump") global.get $count i32.const 1 i32.add global.set $count)
  (start $bump)
  (func (export "count") (result i32) call $bump global.get $count)
  (func (export "initial") (result i32) i32.const 0 i32.load)
  (func (export "overwrite") (result i32)
    i32.const 1 i32.const 4660 i32.store16 align=1 i32.const 0 i32.load)
  (func (export "repeat") (param $n i32) (param $addr i32) (param $stride i32)
        (result i32) (local $sum i32)
    (loop $again
      local.get $n i32.const 1 i32.and local.get $stride i32.mul local.get $n i32.store
      local.get $sum local.get $addr i32.load i32.add local.set $sum
      local.get $n i32.const 1 i32.sub local.tee $n br_if $again)
    local.get $sum)
  (func (export "store") i32.const 65535 i32.const -1 i32.store8)
  (func (export "cross") i32.const 65535 i32.const -1 i32.store16)
  (func (export "grow") (param i32) (result i32) local.get 0 memory.grow)
  (func (export "size") (param i32) (result i32) local.get 0 memory.grow drop memory.size)
  (func (export "zero") (result i64) i32.const 1 memory.grow drop i32.const 65536 i64.load)
  (func (export "preserve") (result i32) i32.const 1 memory.grow drop i32.const 0 i32.load)
  (func (export "grow-store") (result i32)
    i32.const 1 memory.grow drop
    i32.const 0 i32.const -2 i32.store16 offset=65535 align=1
    i32.const 65534 i32.load16_s offset=1 align=1)
  (func (export "skip-store") (param i32)
    local.get 0 br_if 0
    i32.const 0 i32.const 0 i32.store)
  (func $old (param i32) unreachable)
  (func $new (param i32) i32.const 0 local.get 0 i32.store i32.const 37 local.set 0)
  (func (export "bounce") (type $callback)
    call $bump
    local.get 0 i32.const 1 call_indirect (type $callback)
    local.get 0 i32.add i32.const 65536 i32.load i32.add)
  (func (export "share") (param i32) (result i32)
    i32.const 9 local.get 0 call_indirect (type $write)
    i32.const 0 i32.load local.get 0 i32.add)
  (func $fail (export "propagate") i32.const 0 call $old)
  (func (export "load") (param i32) (result i64) local.get 0 i64.load)
  (func (export "last") (result i32)
    i32.const 65535 memory.grow drop
    i32.const -1 i32.const 255 i32.store8
    i32.const -1 i32.load8_s)
  (func (export "wrap") (result i32)
    i32.const 65535 memory.grow drop i32.const -1 i32.load8_u offset=1))
"""
[(case, mem)] = script_modules("linear", linear)
run(mem, 0, b"0\n1\n1\n2\n", "--get", "current", "--invoke", "count",
    "--get", "current", "--invoke", "count")
run(mem, 1, b"", "--get", "count")
run(mem, 1, b"", "--invoke", "current")
run(mem, 2, b"", "--get", "current", "1")
run(mem, 2, b"", "--get")
run(mem, 2, b"", "--instantiate", "extra")
counter_path = str(output / "linear.0.wasm")
provider = ["--link", "counter", counter_path]
run(mem, 0, b"1\n0\n1\n1\n", *provider, "--invoke-from", "counter", "count", "--get", "current",
    "--invoke", "count", "--get-from", "counter", "current")
# Cross each size threshold, then force a mismatch in each vector
# of the second 128-byte iteration and in the remaining scalar tail.
names = [(n, n - 1) for n in (1, 2, 4, 7, 8, 9, 31, 32, 33, 159, 160, 161)]
names.extend((289, i) for i in (0, 127, 128, 161, 194, 227, 256, 288))
for size, position in names:
    a = "x" * size
    b = a[:position] + ("y" if position % 2 else "w") + a[position + 1:]
    pair = ["--link", a, counter_path, "--link", b, counter_path]
    run(mem, 0, b"1\n0\n1\n", *pair, "--invoke-from", b, "count",
        "--get-from", a, "current", "--get-from", b, "current")
    run(mem, 1, b"", *pair, "--link", b, counter_path, "--instantiate")
# The consumer installs a callback in its provider's table. Each suspended
# frame resumes in its own module after the innermost callback grows memory.
callback_wat = """(module
  (import "counter" "current" (global $count (mut i32)))
  (import "counter" "bounce" (func $bounce (param i32) (result i32)))
  (import "counter" "mem" (memory 1))
  (import "counter" "bump" (func $start))
  (import "counter" "table" (table 2 funcref))
  (start $start)
  (export "run" (func $bounce))
  (elem (i32.const 1) $back)
  (func $back (param i32) (result i32)
    local.get 0 if (result i32)
      i32.const 100 local.get 0 i32.const 1 i32.sub call $bounce i32.add
    else
      i32.const 1 memory.grow drop
      i32.const 65536 global.get $count i32.store
      i32.const 10
    end))"""
callback = helper_module("callback", callback_wat).read_bytes()
check_fuel(callback, 117, b"336\n5\n5\n", *provider, "--invoke", "run", "3",
           "--get-from", "counter", "current", "--invoke-from", "counter", "load", "65536", pages=2)
run(callback, 3, b"", *provider, "--memory-pages", "1", "--invoke", "run", "3")
run(callback, 3, b"", *provider, "--invoke-from", "counter", "share", "1")
run(callback, 4, b"", *provider, "--invoke", "run", "512")

# A start trap hides the consumer's exports. Its callback is still reachable
# through the provider, with the start function's global update intact.
failed_callback = helper_module("failed_callback", callback_wat.replace(
    "(start $start)", "(func $fail call $start unreachable) (start $fail)")).read_bytes()
after_trap = [*provider, "--expect-start-trap"]
check_fuel(failed_callback, 116, b"336\n5\n", *after_trap, "--invoke-from", "counter",
           "bounce", "3", "--get-from", "counter", "current", pages=2)
run(failed_callback, 1, b"", *after_trap, "--get-from", "counter", "current", "--invoke", "run", "3")

run(mem, 1, b"", *provider, *provider, "--instantiate")
run(mem, 1, b"", *provider, "--get-from", "missing", "current")
run(mem, 2, b"", *provider, "--validate")
run(mem, 2, b"", "--link", "absent", str(output / "missing.wasm"), "--instantiate")
run(mem, 2, b"", "--link", "incomplete")
run(mem, 2, b"", "--invoke-from", "counter")
run(mem, 3, b"", "--invoke", "count", "--invoke", "cross")
run(mem, 1, b"", "--invoke", "count", "--invoke", "missing")
run(mem, 2, b"", "--invoke", "count", "--invoke")
for export in ("initial", "preserve"):
    run(mem, 0, b"%d\n" % 0x0403FF01, "--invoke", export)
run(mem, 0, b"%d\n0\n" % 0x0403FF01, "--invoke", "skip-store", "1", "--invoke", "initial",
    "--invoke", "skip-store", "0", "--invoke", "initial")
run(mem, 0, b"%d\n" % 0x04123401, "--invoke", "overwrite")
run(mem, 0, b"", "--invoke", "store")
run(mem, 3, b"", "--invoke", "cross")
check_fuel(mem, 19, b"9\n", "--invoke", "share", "0", pages=1)
# Startup grows memory, calls through the initialized table and writes a
# global. Later exports must see all three effects in the same instance.
started = linear.replace("(start $bump)", """
  (func $init
    i32.const 1 memory.grow global.set $count
    i32.const 42 i32.const 0 call_indirect (type $write)
    i32.const 65536 global.get $count i32.store)
  (start $init)""")
initialized = helper_module("started", started).read_bytes()
# The void call contributes no number. A final trap or fuel limit must
# discard earlier replies, including the two reads of the same global.
batch = ("--invoke", "initial", "--get", "current", "--invoke", "store",
         "--invoke", "load", "65536", "--invoke", "count", "--get", "current")
check_fuel(initialized, 34, b"42\n1\n1\n2\n2\n", *batch, pages=2)
run(initialized, 3, b"", *batch, "--invoke", "load", "131072")
# No page for the initial allocation. With one page, growth fails and
# the start function traps when it tries to write to the second page.
run(initialized, 4, b"", "--memory-pages", "0", *batch)
run(initialized, 3, b"", "--memory-pages", "1", *batch)
run(initialized, 4, b"", "--memory-pages", "2", "--fuel", "0", *batch)
# Requests are checked in order. A wrong export kind, argument or
# provider discards earlier results, but cannot mask an earlier failure.
for bad_request in (("--get", "initial"), ("--invoke", "current"),
                    ("--invoke", "load", "4294967296"), ("--get-from", "absent", "g")):
    run(initialized, 1, b"", *batch, *bad_request)
run(initialized, 3, b"", *batch, "--invoke", "load", "131072", "--get", "missing")
run(initialized, 4, b"", "--fuel", "33", *batch, "--get", "missing")
run(initialized, 1, b"", *batch, "--get", "missing", "--invoke", "load", "131072")
for slot in ("1", "2", "4294967295"):
    run(mem, 3, b"", "--invoke", "share", slot)
run(mem, 4, b"", "--fuel", "7", "--invoke", "propagate")
run(mem, 3, b"", "--fuel", "8", "--invoke", "propagate")
run(mem, 3, b"", "--invoke", "propagate")
run(mem, 0, b"1\n", "--invoke", "grow", "0")
run(mem, 0, b"1\n", "--invoke", "grow", "65535")
run(mem, 0, b"4294967295\n", "--invoke", "grow", "65536")
run(mem, 0, b"65536\n", "--invoke", "size", "65535")
run(mem, 0, b"1\n", "--invoke", "size", "4294967295")
run(mem, 0, b"0\n", "--invoke", "zero")
# Touch the final byte, read a hole, then alternate stores across two pages.
run(mem, 0, b"4294967295\n0\n%d\n60\n2\n1\n" % 0x0403FF01, "--invoke", "last",
    "--invoke", "load", "2147483648", "--invoke", "initial",
    "--invoke", "repeat", "10", "0", "65536", "--invoke", "load", "0", "--invoke", "load", "65536")
run(mem, 3, b"", "--invoke", "wrap")

# Only successful growth consumes pages. Each distinct instance starts with one.
run(header, 0, b"", "--memory-pages", "0", "--usage", "--instantiate",
    stderr=b"fuel=0 memory_pages=0 output_bytes=0\n")
run(mem, 4, b"", "--memory-pages", "0", "--instantiate")
run(mem, 4, b"", *provider, "--memory-pages", "1", "--instantiate")
run(mem, 0, b"4294967295\n1\n%d\n2\n" % 0x0403FF01, "--memory-pages", "2",
    "--invoke", "grow", "2", "--invoke", "grow", "1", "--invoke", "preserve", "--invoke", "grow", "0")
grow_counter = ["--invoke-from", "counter", "grow", "1"]
run(mem, 0, b"1\n4294967295\n1\n", "--memory-pages", "3", *provider, "--usage",
    "--fuel", "100", *grow_counter, "--invoke", "grow", "1", "--invoke", "size", "4294967295",
    stderr=b"fuel=21 memory_pages=3 output_bytes=0\n")
# The store straddles the original page boundary. Only the main memory grows.
run(mem, 0, b"4294967294\n0\n", "--memory-pages", "3", *provider, "--usage",
    "--invoke", "grow-store", "--invoke-from", "counter", "load", "65528",
    stderr=b"fuel=22 memory_pages=3 output_bytes=0\n")
# Denied growth returns normally. The store traps on its own step.
for fuel, status in ((10, 4), (11, 3)):
    run(mem, status, b"", "--memory-pages", "1", "--fuel", str(fuel), "--invoke", "grow-store")
run(mem, 0, b"4294967295\n1\n65536\n", *provider, "--memory-pages", "65538",
    "--invoke", "grow", "65536", "--invoke", "grow", "65535", "--invoke", "grow", "0")

bad = linear.replace("(data (i32.const 1) ", "(data (i32.const 65536) ")
[(case, mem)] = script_modules("bad_segment", bad)
run(mem, 1, b"", "--invoke", "initial")
run(mem, 1, b"", "--instantiate")
# Budget exhaustion is distinct from a link failure. Failed placement frees the reservation.
for pages, status, result in (("1", 4, b""), ("2", 0, b"1\n")):
    run(mem, status, result, *provider, "--usage", "--memory-pages", pages, "--expect-link-failure",
        *grow_counter, stderr=b"" if status else b"fuel=8 memory_pages=2 output_bytes=0\n")

# A full memory ends at 2**32, while the largest table ends one slot
# earlier. An empty element segment may start exactly at that endpoint.
for name, offset, data in (("full", -2, "A"), ("past_table", -1, "A"), ("past_memory", -2, "AB")):
    edge = helper_module(name, f"""(module
      (type $read (func (result i32)))
      (memory 65536)
      (table 4294967295 funcref)
      (data (i32.const -1) "{data}")
      (elem (i32.const {offset}) $last)
      (elem (i32.const -1) func)
      (func $last (type $read) i32.const -1 i32.load8_u)
      (func (export "read") (type $read) i32.const -2 call_indirect (type $read)))""").read_bytes()
    run(edge, 0, b"", "--validate")
    run(edge, 4, b"", "--memory-pages", "65535", "--instantiate")
    if name == "full":
        run(edge, 0, b"65\n", "--memory-pages", "65536", "--invoke", "read")
    else:
        run(edge, 1, b"", "--memory-pages", "65536", "--instantiate")

bad = linear.replace("(start $bump)", "(start $fail)")
[(case, mem)] = script_modules("trapping_start", bad)
run(mem, 3, b"", "--invoke", "initial")
for module in (mem, trapping_start):
    run(module, 3, b"", "--instantiate")
run(header, 3, b"", "--link", "bad", str(output / "trapping_start.0.wasm"), "--instantiate")
start_origin, start_forwarder = output / "start_provider.wasm", output / "start_relay.wasm"
start_forwarder.write_bytes(start_relay)
start_env = ["--link", "env", str(start_origin)]
start_chain = [*start_env, "--link", "b", str(start_forwarder)]
trap, returned, ended = start_cases
for start_bytes, expected in ((trap, 3), (returned, 0), (ended, 0)):
    start_origin.write_bytes(start_bytes)
    run(header, 0, b"", *start_chain, "--instantiate")
    run(imported_start, expected, b"", *start_chain, "--instantiate")

read_global = ["--invoke-from", "env", "g"]
for start_bytes, mode in ((write_trap, ["--expect-start-trap"]), (write_return, [])):
    start_origin.write_bytes(start_bytes)
    run(header, 0, b"0\n", *start_chain, *read_global)
    run(imported_start, 0, b"42\n", *start_chain, *mode, *read_global)

# The pending store of the returned byte runs only on normal completion.
# On a nested trap the provider retains its global and its own byte store.
inspect_provider = [*read_global, "--invoke-from", "env", "r"]
for caller in (calling_start(), calling_start(indirect=True)):
    start_origin.write_bytes(updating_provider(False))
    run(caller, 0, b"42\n%d\n7\n" % 0x2a2a, *start_env, *inspect_provider, "--get", "g")
    start_origin.write_bytes(updating_provider(True))
    run(caller, 0, b"42\n42\n", *start_env, "--expect-start-trap", *inspect_provider)
    run(caller, 1, b"", *start_env, "--expect-start-trap", *inspect_provider, "--get", "g")

# Neither startup failure nor a later fault exposes the failed module's exports.
observe = [*provider, "--expect-start-trap", "--get-from", "counter", "current"]
for module in (mem, trapping_start):
    run(module, 0, b"0\n", *observe)
run(mem, 0, b"0\n4294967295\n", "--usage", "--memory-pages", "2", *observe, *grow_counter,
    stderr=b"fuel=11 memory_pages=2 output_bytes=0\n")
run(mem, 1, b"", *observe, "--invoke", "initial")
run(header, 1, b"", *observe)
run(header, 2, b"", "--expect-start-trap", "--invoke", "initial")
run(b"bad", 1, b"", *observe)
run(header, 3, b"", "--link", "bad", str(output / "trapping_start.0.wasm"), *observe)
# The provider's second byte is 255. Adding 43 and storing the low byte gives 42.
# The failing instruction must leave both earlier writes visible to the provider.
unchanged = [*provider, "--expect-link-failure", "--invoke-from", "counter", "initial"]
for name, failing in (
    ("mutate", "i32.const 65535 i32.const 42 i32.store"),
    ("packed", "i32.const 65534 i32.const 42 i32.store16 offset=1"),
    ("wrapped", "i32.const -1 i32.const 42 i32.store8 offset=1"),
    ("read-past-end", "i32.const 0 i32.const 65535 i32.load16_u i32.store8"),
    ("divide-zero", "i32.const 0 i32.const 0 i32.load8_u i32.const 0 i32.div_u i32.store8"),
):
    source = f"""(module
      (import "counter" "count" (func $bump (result i32)))
      (import "counter" "mem" (memory 1))
      (func $start
        (drop (call $bump))
        i32.const 0 i32.const 1 i32.load8_u i32.const 43 i32.add i32.store8
        i32.const 65534 i64.const 0xabcdef i64.store16
        {failing}
        i32.const 0 i32.const 7 i32.store8)
      (start $start))"""
    mutate = helper_module(name, source).read_bytes()
    run(mutate, 0, b"1\n%d\n%d\n" % (0x0403FF2A, 0xCDEF << 48), *observe,
        "--invoke-from", "counter", "initial", "--invoke-from", "counter", "load", "65528")
    run(mutate, 3, b"", *provider, "--instantiate")
    run(mutate, 1, b"", *unchanged)

# Stage the first write, then fail to place a later segment. The original
# provider's memory must still be readable and unchanged.
placement = helper_module("placement", """(module
  (import "counter" "mem" (memory 1))
  (data (i32.const 0) "abcd")
  (data (i32.const 65536) "x"))""").read_bytes()
run(placement, 0, b"%d\n" % 0x0403FF01, *unchanged)
run(placement, 1, b"", *observe)
run(header, 1, b"", *unchanged)
run(b"bad", 1, b"", *unchanged)

# Re-exports retain the original limits and the current size after growth.
grown = helper_module("grown", """(module
  (import "spectest" "memory" (memory 1))
  (import "spectest" "table" (table 1 funcref))
  (export "mem" (memory 0))
  (export "tab" (table 0))
  (global (export "slot") i32 (i32.const 1))
  (type $read (func (result i32)))
  (func (export "read_slot") (result i32) i32.const 1 call_indirect (type $read))
  (func $grow (drop (memory.grow (i32.const 1))))
  (start $grow))""")
consumer_path = helper_module("consumer", """(module
  (import "grown" "mem" (memory 2 2))
  (import "grown" "tab" (table 10 20 funcref))
  (import "grown" "slot" (global $slot i32))
  (global $copy (export "slot") i32 (global.get $slot))
  (export "mem" (memory 0))
  (export "tab" (table 0))
  (elem (global.get $slot) $first)
  (elem (global.get $slot) $last)
  (func $first (result i32) i32.const 0)
  (func $last (export "last") (result i32) global.get $copy i32.load8_u offset=65535)
  (data (i32.const 65532) "abcdefgh")
  (data (i32.const 65535) "ab")
  (data (i32.const 65535) "XY")
  (data (i32.const 65536) "")
  (data (i32.const 131068) "\\ff\\00\\00\\80")
  (data (i32.const 131072) "")
  (func (export "byte_s") (result i32) i32.const 131068 i32.load8_s)
  (func (export "byte_u") (result i32) i32.const 131068 i32.load8_u)
  (func (export "word_s") (param i32) (result i64) local.get 0 i64.load32_s offset=1)
  (func (export "word_u") (param i32) (result i64) local.get 0 i64.load32_u offset=1)
  (func (export "size") (result i32) memory.size)
  (func (export "read") (result i64) i32.const 65532 i64.load)
  (func (export "signed") (result i64)
    i32.const 65532 i64.const 0x12348000 i64.store16 offset=3 align=1
    i32.const 65534 i64.load16_s offset=1 align=1)
  (func (export "overwrite") i32.const 65534 i32.const 0x12345678 i32.store))""")
consumer = consumer_path.read_bytes()
through_alias = [*spectest_link, "--link", "grown", str(grown), "--invoke", "size"]
# The re-exporter calls the last installed function through its original table.
# Its copied global selects the byte just across the shared page boundary.
run(consumer, 0, b"2\n89\n", *through_alias, "--invoke-from", "grown", "read_slot")
# Allocate unrelated resources between writers. The final callback adds
# the untouched X (88) and the newly written Z (90) via the old reader.
later = helper_module("later", """(module
  (import "consumer" "mem" (memory 2 2))
  (import "consumer" "tab" (table 10 20 funcref))
  (import "consumer" "slot" (global $slot i32))
  (import "consumer" "last" (func $last (result i32)))
  (data (i32.const 65536) "Z")
  (func $next (result i32) call $last i32.const 65535 i32.load8_u i32.add)
  (elem (global.get $slot) $next))""").read_bytes()
chain = [*through_alias[:-2], "--link", "consumer", str(consumer_path), "--link", "other", str(spectest)]
run(later, 0, b"178\n", *chain, "--invoke-from", "grown", "read_slot")
run(consumer, 0, b"2\n", "--usage", "--memory-pages", "2", *through_alias,
    stderr=b"fuel=6 memory_pages=2 output_bytes=0\n")
# Two distinct allocations and three aliases. Only the original slots
# contribute to the total, including the page grown by the start function.
run(consumer, 0, b"2\n", "--usage", "--memory-pages", "4", *provider, *through_alias,
    stderr=b"fuel=11 memory_pages=3 output_bytes=0\n")
run(consumer, 1, b"", "--memory-pages", "1", *through_alias)
run(consumer, 1, b"", "--link", "grown", str(grown), *spectest_link, "--instantiate")

# Deny growth so both resources meet the requested minimum. Narrow
# one maximum at a time, keeping the other import and all names fixed.
alias = [*spectest_link, "--link", "grown", str(grown), "--memory-pages", "1"]
for mem_max, table_max in ((2, 20), (1, 20), (2, 19)):
    limits = helper_module(f"limits_{mem_max}_{table_max}", f"""(module
      (import "grown" "mem" (memory 1 {mem_max}))
      (import "grown" "tab" (table 10 {table_max} funcref)))""").read_bytes()
    mode = [] if (mem_max, table_max) == (2, 20) else ["--expect-link-failure"]
    run(limits, 0, b"666\n", *alias, *mode, "--get-from", "spectest", "global_i32")

# Overlapping segments and an unaligned store both span the page boundary.
run(consumer, 0, b"2\n%d\n%d\n" % (int.from_bytes(b"abcXYfgh", "little"),
                                  int.from_bytes(b"ab\x78\x56\x34\x12gh", "little")),
    *through_alias, "--invoke", "read", "--invoke", "overwrite", "--invoke", "read")
# Truncate to the low 16 bits, then sign-extend exactly 0x8000 across pages.
run(consumer, 0, b"2\n%d\n%d\n" % ((1 << 64) - 32768, int.from_bytes(b"abc\x00\x80fgh", "little")),
    *through_alias, "--invoke", "signed", "--invoke", "read")

# At the end of the grown memory, read 0xff and 0x800000ff both ways.
run(consumer, 0, b"2\n%d\n255\n%d\n%d\n" % (0xffffffff, 0xffffffff800000ff, 0x800000ff),
    *through_alias, "--invoke", "byte_s", "--invoke", "byte_u",
    "--invoke", "word_s", "131067", "--invoke", "word_u", "131067")
for name in ("word_s", "word_u"):
    run(consumer, 3, b"", *through_alias, "--invoke", name, "131068")

# Inputs participate in normal linking, including re-exports and table calls.
payload = output / "payload.bin"
payload.write_bytes(b"\x00\x80\xff")
supplied = ["--input", "payload", str(payload)]
# Two imports share one slot. The imported length and its local copy stay
# independent of that slot, even with a memory in the import list.
shared_globals = helper_module("shared_globals", """(module
  (import "counter" "current" (global $write (mut i32)))
  (import "counter" "mem" (memory 1))
  (import "payload" "length" (global $length i32))
  (import "counter" "current" (global $read (mut i32)))
  (global (export "copy") i32 (global.get $length))
  (func (export "extend") (result i32)
    i32.const 1 memory.grow global.set $write
    global.get $read global.get $read i32.const 1 i32.ne br_if 0 drop
    i32.const 0 global.get $length i32.store offset=65536
    i32.const 1 i32.load8_u offset=65535)
  (func (export "update") (result i32)
    (block $done (result i32)
      (loop
        i32.const 42 global.set $write
        global.get $read br $done)
      unreachable)))""").read_bytes()
check_fuel(shared_globals, 13, b"42\n42\n3\n3\n", *provider, *supplied, "--invoke", "update",
           "--get-from", "counter", "current", "--get-from", "payload", "length",
           "--get", "copy", pages=1)

# A successful growth changes both aliases. A second attempt at the
# page limit leaves the bytes in the provider and returns through br_if.
extend = (*provider, *supplied, "--memory-pages", "2", "--invoke", "extend",
          "--get-from", "counter", "current", "--invoke", "extend",
          "--get-from", "counter", "current", "--invoke-from", "counter", "load", "65536",
          "--invoke-from", "payload", "read", "2")
check_fuel(shared_globals, 33, b"3\n1\n4294967295\n4294967295\n3\n255\n", *extend, pages=2)

relay = helper_module("relay", """(module
  (import "payload" "length" (global i32))
  (import "payload" "read" (func (param i32) (result i32)))
  (export "size" (global 0))
  (export "byte" (func 0)))""")
reader = helper_module("reader", """(module
  (type $byte (func (param i32) (result i32)))
  (import "relay" "size" (global $n i32))
  (import "relay" "byte" (func $read (type $byte)))
  (table 1 funcref)
  (elem (i32.const 0) $read)
  (memory 1)
  (func $copy i32.const 0 global.get $n i32.const 1 i32.sub call $read i32.store8)
  (start $copy)
  (func (export "saved") (result i32) i32.const 0 i32.load8_u)
  (func (export "at") (param i32) (result i32)
    local.get 0 i32.const 0 call_indirect (type $byte)))""").read_bytes()
forward = ["--link", "relay", str(relay)]
run(reader, 0, b"3\n255\n0\n128\n255\n", *supplied, *forward, "--get-from", "relay", "size",
    "--invoke", "saved", "--invoke", "at", "0", "--invoke-from", "relay", "byte", "1",
    "--invoke", "at", "2")
for index in ("3", "4294967295"):
    run(reader, 3, b"", *supplied, *forward, "--invoke", "saved", "--invoke", "at", index)
run(reader, 1, b"", *forward, *supplied, "--instantiate")
run(relay.read_bytes(), 1, b"", "--instantiate")
run(header, 1, b"", *supplied, *supplied, "--instantiate")
run(header, 1, b"", *supplied, "--link", "payload", str(relay), "--instantiate")
run(header, 1, b"", *supplied, "--invoke-from", "payload", "read", "4294967296")
run(header, 2, b"", *supplied, "--validate")
run(header, 2, b"", "--input", "payload", str(output / "absent.bin"), "--instantiate")
run(header, 2, b"", "--input", "payload")
for decl in ('"read" (func (param i64) (result i32))', '"length" (global (mut i32))',
             '"memory" (memory 1)', '"write" (func (param i32 i32))'):
    wrong = helper_module("wrong", f'(module (import "payload" {decl}))')
    run(wrong.read_bytes(), 0, b"3\n", *supplied, "--expect-link-failure",
        "--get-from", "payload", "length")

# The second segment overwrites a function of the wrong type. Both
# startup and copy must resolve the new entry before calling the sink.
writer = helper_module("writer", """(module
  (type $put (func (param i32)))
  (import "payload" "read" (func $read (param i32) (result i32)))
  (import "sink" "write" (func $write (type $put)))
  (export "put" (func $write))
  (table 1 funcref)
  (elem (i32.const 0) $read)
  (elem (i32.const 0) $write)
  (func $start i32.const 0 call $read i32.const 0 call_indirect (type $put))
  (start $start)
  (func (export "copy") (param i32) (result i32)
    local.get 0 call $read i32.const 0 call_indirect (type $put)
    i32.const 42))""")
sink = ["--output", "sink", "3"]
copy = ["--invoke", "copy", "1", "--invoke", "put", "255"]
binary = writer.read_bytes()
run(binary, 0, b"\x00", *supplied, *sink, "--instantiate")
run(binary, 0, b"\x00\x80\xff", *sink, *supplied, *copy, "--get-from", "payload", "length")
# No output or usage may escape if a later request fails after the start wrote a byte.
run(binary, 1, b"", "--usage", *supplied, *sink, *copy, "--invoke", "missing")
run(binary, 4, b"", "--usage", *supplied, "--output", "sink", "2", *copy)
run(binary, 4, b"", *supplied, "--output", "sink", "0", "--instantiate")
run(binary, 3, b"", "--usage", *supplied, *sink, "--invoke", "copy", "3")
run(binary, 1, b"", *supplied, *sink, "--invoke", "missing")
# Both imports need a matching name, even when a provider has the right type.
run(binary, 1, b"", *supplied, "--instantiate")
run(binary, 1, b"", *sink, "--instantiate")
run(binary, 1, b"", *supplied, "--output", "other", "3", "--instantiate")
for value in ("256", "4294967295"):
    run(binary, 3, b"", *supplied, *sink, "--invoke", "put", value)
    # The start filled the sink. Invalid bytes still trap before the quota check.
    run(binary, 3, b"", *supplied, "--output", "sink", "1", "--invoke", "put", value)
linked = ["--link", "writer", str(writer)]
send = ["--invoke-from", "sink", "write", "10"]
# Cross the initial allocation and two doublings, then exhaust the quota.
sequence = [arg for x in range(17) for arg in (*send[:3], str(x))]
check_fuel(header, 17, bytes(range(17)), "--output", "sink", "17", *sequence)
run(header, 4, b"", "--output", "sink", "17", *sequence, *send)
run(header, 0, b"\x00\n\xff", *supplied, *sink, *linked, *send, "--invoke-from", "writer", "put", "255")
# Seven steps per start, eight for copy (including both host calls), one for put.
check_fuel(binary, 7, b"\x00", *supplied, *sink, "--instantiate")
check_fuel(binary, 16, b"\x00\x80\xff", *supplied, "--memory-pages", "0", *sink, *copy,
           "--get-from", "payload", "length")
check_fuel(binary, 15, b"\x00\x00\n", *supplied, *sink, *linked, *send)
run(binary, 4, b"", *supplied, *sink, *linked, "--fuel", "13", "--instantiate")
run(binary, 2, b"", "--fuel", "12", *supplied, "--fuel", "12", *sink, "--instantiate")
check_fuel(header, 0, b"3\n", *supplied, "--get-from", "payload", "length")
run(header, 1, b"", *supplied, *linked, *sink, "--instantiate")
run(header, 1, b"", *sink, "--output", "second", "1", "--instantiate")
run(header, 1, b"", *supplied, "--output", "payload", "1", "--instantiate")
run(header, 2, b"", *sink, "--validate")
run(header, 2, b"", "--output", "sink")
for limit in ("-1", "abc", "16777217", "18446744073709551616"):
    run(header, 2, b"", "--output", "sink", limit, "--instantiate")
run(header, 0, b"", "--output", "sink", "0", "--instantiate")
run(header, 0, b"\n", "--output", "sink", "16777216", *send)
wrong = helper_module("wrong", '(module (import "sink" "write" (func (param i32) (result i32))))')
check_fuel(wrong.read_bytes(), 1, b"\n", *sink, "--expect-link-failure", *send)

# Each recursive return calls writer.copy, which reads the input and writes
# through its own table. The writer's start and all three copies share a sink.
copy_wat = callback_wat.replace(
    "(start $start)", '(import "writer" "copy" (func $copy (param i32) (result i32))) (start $start)'
).replace("call $bounce i32.add", "call $bounce i32.add local.get 0 i32.const 1 i32.sub call $copy drop")
copy_back = helper_module("copy_back", copy_wat).read_bytes()
copies = [*linked, "--invoke", "run", "3"]
check_fuel(copy_back, 160, b"\x00" + payload.read_bytes(), *provider, *supplied, "--output", "sink", "4", *copies, pages=2)
run(copy_back, 4, b"", *provider, *supplied, *sink, *copies)
run(copy_back, 3, b"", *provider, *supplied, "--output", "sink", "8", *linked, "--invoke", "run", "4")

# An explicitly expected startup trap preserves earlier writes, including the budget used.
bad_write = helper_module("bad_write", """(module
  (import "sink" "write" (func $write (param i32)))
  (func $start i32.const 65 call $write i32.const 256 call $write)
  (start $start))""").read_bytes()
run(bad_write, 3, b"", *sink, "--instantiate")
run(bad_write, 0, b"A\n", *sink, "--expect-start-trap", *send)
run(bad_write, 4, b"", "--output", "sink", "1", "--expect-start-trap", *send)
check_fuel(bad_write, 7, b"A\n", *sink, "--expect-start-trap", *send)
# An invalid byte traps even if an earlier write already filled the sink.
# Preserve that prefix across the expected trap and a subsequent request.
check_fuel(bad_write, 6, b"A", "--output", "sink", "1", *supplied,
           "--expect-start-trap", "--get-from", "payload", "length")
print("Passed bounded output, shared execution fuel and failure handling")

# Even a module with a trapping start is just data when passed as input.
other = output / "trapping_start.0.wasm"
# Loading a second input after the relay cannot change the first read.
check_fuel(reader, 17, b"97\n128\n255\n", *supplied, *forward, "--input", "other", str(other),
           "--invoke-from", "other", "read", "1", "--invoke", "at", "1", "--invoke", "saved",
           pages=1)
run(header, 0, b"97\n128\n3\n%d\n1\n" % other.stat().st_size, *provider, *supplied,
    "--input", "other", str(other), "--invoke-from", "other", "read", "1",
    "--invoke-from", "payload", "read", "1", "--get-from", "payload", "length",
    "--get-from", "other", "length", "--invoke-from", "counter", "count")
payload.write_bytes(b"")
run(header, 0, b"0\n", *supplied, "--get-from", "payload", "length")
run(header, 3, b"", *supplied, "--invoke-from", "payload", "read", "0")
run(reader, 0, b"0\n", *supplied, *forward, "--expect-start-trap", "--get-from", "payload", "length")
with payload.open("wb") as stream:
    stream.seek(16 * 1024 * 1024 - 1)
    stream.write(b"\xff")
run(header, 0, b"16777216\n255\n", *supplied, "--get-from", "payload", "length",
    "--invoke-from", "payload", "read", "16777215")
with payload.open("ab") as stream:
    stream.write(b"\x00")
run(header, 2, b"", *supplied, "--instantiate")
payload.unlink()
print("Passed read-only input imports, calls, bounds and file size limits")


# Function bodies decode independently of linking and instantiation. The
# named functions, globals and types in linking.wast resolve to these indices.
modules = script_modules("linking", invoke=(62, 19))
expected_code = [
    b"(code (call 1) (end))\n(code (i32.const 02) (end))\n",
    b"(code (call 0) (end))\n(code (call 3) (end))\n(code (i32.const 03) (end))\n",
    b"", b"", b"",
    b"(code (global.get 0) (end))\n(code (global.get 1) (end))\n"
    b"(code (local.get 0) (global.set 1) (end))\n",
    b"(code (global.get 2) (end))\n",
    b"", b"",
    b"(code (i32.const 04) (end))\n(code (i32.const 7c) (end))\n"
    b"(code (local.get 0) (call_indirect (type 0)) (end))\n",
    b"(code (i32.const 05) (end))\n(code (local.get 0) (call 0) (end))\n"
    b"(code (local.get 0) (call_indirect (type 1)) (end))\n",
    b"(code (i32.const 06) (end))\n(code (local.get 0) (call_indirect (type 0)) (end))\n",
    b"(code (end))\n", b"", b"", b"(code (end))\n",
    *([b"(code (i32.const 00) (end))\n"] * 3),
    *([b"(code (local.get 0) (i32.load8_u align_log2=0 offset=0) (end))\n"] * 3),
    b"", b"", b"(code (local.get 0) (memory.grow) (end))\n", b"", b"", b"(code (end))\n",
    b"(code (i32.const 00) (i32.load8_u align_log2=0 offset=0) (end))\n"
    b"(code (i32.const 00) (call_indirect (type 0)) (end))\n",
    b"(code (i32.const adbd03) (end))\n(code (unreachable) (end))\n",
]
if len(modules) != len(expected_code):
    raise SystemExit(f"unexpected linking.wast module count {len(modules)}")
for (_, data), expected in zip(modules, expected_code):
    check_declarations("--code", data, expected)
print(f"Passed function bodies in all {len(modules)} modules from linking.wast")


# Compare the ordered control instructions, including result types and every
# branch label. Type errors and unknown labels still have valid encodings.
control = rb"(?:block|loop|if|else|end|br|br_if|br_table)\b"
for name, count, returns, traps in (
    ("block", 128, 41, 0), ("loop", 13, 66, 0), ("if", 53, 87, 1),
    ("br", 21, 63, 0), ("br_if", 30, 88, 0), ("br_table", 22, 146, 0),
):
    modules = script_modules(name, invoke=(returns, traps))
    binaries = [data for case, data in modules if case in ("module", "assert_invalid")]
    if len(binaries) != count:
        raise SystemExit(f"unexpected {name}.wast binary count {len(binaries)}")
    for i, data in enumerate(binaries):
        dump = subprocess.check_output([sys.argv[4], "-d", "-"], input=data, timeout=5)
        decoded = subprocess.check_output([sys.argv[1], "--code"], input=data, timeout=5)
        decoded = re.sub(rb" \(result ([if]\d+)\)", rb" \1", decoded)
        expected = re.findall(rb"\| +(" + control + rb".*)", dump)
        actual = re.findall(rb"\((" + control + rb"[^()]*)\)", decoded)
        if not expected or actual != expected:
            raise SystemExit(f"control instructions differ from WABT in {name}.wast binary {i}")
    print(f"Matched WABT control instructions in {count} binaries from {name}.wast")


# The last start.wast module traps only when instantiated. Its declaration is valid.
modules = script_modules("start", invoke=(6, 0))
indices = [None, None, None, 2, 2, 1, 1, 0, 0]
if len(modules) != len(indices):
    raise SystemExit(f"unexpected start.wast module count {len(modules)}")
for (case, data), index in zip(modules, indices):
    if (case == "assert_invalid") != (index is None):
        raise SystemExit(f"unexpected start.wast assertion {case}")
    expected = None if index is None else b"(start %d)\n" % index
    check_declarations("--start", data, expected)
print("Passed start declarations in all 9 modules from start.wast")

check_declarations("--start", header, b"")
check_declarations("--start", imported + one + body, b"")
start = small_section(8, b"\x00")
local = header + table + one
check_declarations("--start", local + custom + start + custom + body, b"(start 0)\n")
check_declarations("--start", local + small_section(8, b"\x80\x80\x80\x80\x00") + body, b"(start 0)\n")
for bad in ("", "80", "8080808010", "808080808000", "ffffffff0f", "00 00", "01"):
    check_declarations("--start", local + small_section(8, bytes.fromhex(bad)) + custom + body, None)
for bad in (
    header + start, local + start, local + start + start + body, local + body + start,
    local + start + body + b"\x0b", header + mixed + start, header + one + start + body,
    local,  # Check the code count even without a start section.
):
    check_declarations("--start", bad, None)

# Only functions consume indices. The first imported and first local function
# each take an i32. The second of each kind has the required empty signature.
interleaved = small_section(
    2, bytes.fromhex("04 0000 037f00 0000 0001 0000 020000 0000 0002"),
)
two_locals = small_section(3, b"\x02\x01\x00")
two_bodies = small_section(10, bytes.fromhex("02 02000b 02000b"))
for index in range(5):
    target = small_section(8, bytes([index]))
    expected = b"(start %d)\n" % index if index in (1, 3) else None
    module = header + table + interleaved + two_locals + target + two_bodies
    check_declarations("--start", module, expected)
check_declarations("--start", imported + start, None)  # Imported function returns i64.
run(header, 2, b"", "--start", "extra")
print("Passed start section boundaries, import ordering, index and signature checks")


def check_segments(name, mode, examples, unlinkable):
    modules = script_modules(name, invoke=(12, 1) if name == "elem" else None)
    placement_failures = sum(case == "assert_unlinkable" for case, _ in modules)
    if len(modules) != len(examples) or placement_failures != unlinkable:
        raise SystemExit(f"unexpected {name}.wast cases")
    for (case, data), expected in zip(modules, examples):
        if (case == "assert_invalid") != (expected is None):
            raise SystemExit(f"unexpected {name}.wast assertion {case}")
        check_declarations(mode, data, expected)
    print(f"Passed segment declarations in all {len(modules)} modules from {name}.wast")


def elem(offset, *indices):
    expr = "global.get 0" if offset is None else f"i32.const {offset:02x}"
    return (f"(elem 0 ({expr})" + "".join(f" {i}" for i in indices) + ")\n").encode()


# Offsets here are the original immediate bytes. The 12 unlinkable modules have
# valid declarations, even when the segments will not fit at instantiation.
examples = [
    (elem(0) + elem(0, 0, 0)) * 6,
    elem(0, 0), elem(0, 0),
    b"".join(elem(n, 0) for n in (0, 3, 7, 5, 3)),
    b"".join(elem(n, 0) for n in (9, 3, 7, 3, 5)),
    elem(None, 0), elem(None, 0),
    elem(7, 0) + elem(9, 1), elem(9, 0), elem(9, 0),
    elem(0), elem(0), elem(0), elem(20),
    elem(0, 0), elem(0, 0), elem(1, 0), elem(1, 0),
    elem(0, 0), elem(0, 0), elem(0, 0), elem(1),
    *[elem(n, 0) for n in (10, 10, 10, 10, 0x7f, 0x7f, 0x76, 0x76)],
    *([None] * 6),
    *[elem(a, 0) + elem(b, 1) for a, b in ((9, 9), (9, 9), (8, 9), (7, 8), (8, 9))],
]
check_segments("elem", "--elements", examples, unlinkable=12)

check_declarations("--elements", header, b"")
check_declarations("--elements", header + small_section(9, b"\x00"), b"")
table_zero = small_section(4, bytes.fromhex("01 70 00 01"))
empty_segment = small_section(9, bytes.fromhex("01 00 41000b 00"))
check_declarations("--elements", header + table_zero + empty_segment, elem(0))
check_declarations("--elements", header + empty_segment, None)
check_declarations("--elements", imported + table_zero + empty_segment, None)
# Two imported functions and two locals share the function index space.
prefix = header + table + interleaved + two_locals + table_zero + custom
segments = small_section(9, bytes.fromhex("02 00 2380000b 03 03 00 8100 00 4180000b 01 02"))
check_declarations(
    "--elements", prefix + segments + custom + two_bodies,
    b"(elem 0 (global.get 0) 3 0 1)\n(elem 0 (i32.const 8000) 2)\n",
)
for bad in (
    "", "00 00", "01", "01 01 41000b 00", "01 00 41", "01 00 4100 00",
    "01 00 4180808080080b 00", "01 00 23010b 00", "01 00 41000b",
    "01 00 41000b 01", "01 00 41000b 02 00", "01 00 41000b 01 04",
    "01 00 41000b 01 ffffffff0f", "01 00 41000b 01 8080808010",
    "01 00 41000b 00 00", "02 00 41000b 00 00 41000b 01 04",
):
    check_declarations("--elements", prefix + small_section(9, bytes.fromhex(bad)) + custom + two_bodies, None)
check_declarations("--elements", prefix + segments, None)  # Missing code.
check_declarations("--elements", prefix + segments + segments + two_bodies, None)
run(header, 2, b"", "--elements", "extra")
print("Passed element table, offset, function index and segment boundary checks")


def data_segment(offset, payload=""):
    expr = "global.get 0" if offset is None else f"i32.const {offset}"
    return f'(data 0 ({expr}) "{payload}")\n'.encode()


empty = data_segment("00")
first = data_segment("00", "a")
second = data_segment("01", "a")
from_global = data_segment(None, "a")
examples = [
    (empty + data_segment("01", "abcd") + empty + data_segment("00", "abc")) * 3,
    first, first,
    first + data_segment("03", "b") + data_segment("e400", "cde")
    + data_segment("05", "x") + data_segment("03", "c"),
    first + data_segment("01", "b") + data_segment("02", "cde")
    + data_segment("03", "f") + data_segment("02", "g") + data_segment("01", "h"),
    *([from_global] * 4),
    *([first + data_segment("ffff03", "b")] * 2),
    data_segment("ffff07", "a"),
    empty, empty, empty, data_segment("808004"), empty, empty, empty,
    first, first, from_global, from_global, second, second,
    # These declarations are valid even though the segments won't fit at instantiation.
    first, first, first, data_segment("01"), data_segment("01"), from_global,
    *[data_segment(offset, "a") for offset in ("808004", "808008", "7f", "9c7f") for _ in range(2)],
    *([None] * 6),
]
check_segments("data", "--data", examples, unlinkable=14)

memory_zero = small_section(5, bytes.fromhex("01 00 01"))
empty_data = small_section(11, bytes.fromhex("01 00 41000b 00"))
check_declarations("--data", header, b"")
check_declarations("--data", header + custom + data_section + custom, b"")
check_declarations("--data", header + memory_zero + empty_data, empty)
check_declarations("--data", header + table_zero + empty_data, None)
check_declarations("--data", imported + memory_zero + empty_data, None)
# Padded counts, embedded zero, invalid UTF-8, and an offset using the second imported global.
source = small_section(2, bytes.fromhex("03 0000037f01 0000020000 0000037f00"))
payload = small_section(11, bytes.fromhex("8200 00 2381000b 8600 6100ff225c0a 00 4180000b 00"))
check_declarations(
    "--data", header + source + custom + payload + custom,
    b'(data 0 (global.get 1) "a\\00\\ff\\22\\5c\\0a")\n(data 0 (i32.const 8000) "")\n',
)
for bad in (
    "", "00 00", "01", "01 01 41000b 00", "01 00 41", "01 00 4100 00",
    "01 00 4180808080080b 00", "01 00 41000b", "01 00 41000b 80",
    "01 00 41000b ffffffff0f", "01 00 41000b 8080808010", "01 00 41000b 808080808000",
    "02 00 41000b 01 61 00 41000b 01",
):
    check_declarations("--data", header + memory_zero + small_section(11, bytes.fromhex(bad)) + custom, None)
check_declarations("--data", header + memory_zero + empty_data + empty_data, None)
run(header, 2, b"", "--data", "extra")
print("Passed data memory, offset, arbitrary bytes and payload boundary checks")

# Both segment kinds allow global.get only for an immutable imported i32.
local_global = small_section(6, bytes.fromhex("01 7f00 41000b"))
for mode, section_id, target in (("--elements", 9, table_zero), ("--data", 11, memory_zero)):
    offset = small_section(section_id, bytes.fromhex("01 00 23000b 00"))
    for desc in ("7f01", "7e00"):
        source = small_section(2, bytes.fromhex("01 0000 03 " + desc))
        check_declarations(mode, header + source + target + offset, None)
    check_declarations(mode, header + target + local_global + offset, None)


# Reuse the script checks for the other typing rules, including invalid bodies
# that are unnecessary for the section-specific decoder output comparisons.
script_modules("local_get", invoke=(19, 0))
script_modules("local_set", invoke=(19, 0))
script_modules("local_tee", invoke=(55, 0))
script_modules("return", invoke=(63, 0))
calls = script_modules("call", invoke=(60, 1, 2))
# An explicit command budget can also exceed the default per-call limit.
run(calls[0][1], 4, b"", "--invoke", "fib", "24")
run(calls[0][1], 0, b"75025\n", "--fuel", "2000000", "--invoke", "fib", "24")
script_modules("call_indirect", invoke=(103, 13, 2))
script_modules("globals", invoke=(45, 1))
growth = script_modules("memory_grow", invoke=(77, 7))
script_modules("load", invoke=(37, 0))
script_modules("store", invoke=(9, 0))
script_modules("stack", invoke=(3, 0))
script_modules("select", invoke=(88, 6))
script_modules("unreachable", invoke=(4, 57))
for name in (
    "comments", "inline-module", "type", "unreached-invalid",
):
    script_modules(name)

for name, counts in (
    ("break-drop", (3, 0)),
    ("const", (300, 0)),
    ("endianness", (68, 0)),
    ("exports", (6, 0)),
    ("fac", (5, 0, 1)),
    ("float_exprs", (794, 0)),
    ("float_literals", (83, 0)),
    ("float_memory", (60, 0)),
    ("float_misc", (440, 0)),
    ("forward", (4, 0)),
    ("func", (73, 0)),
    ("func_ptrs", (19, 6)),
    ("imports", (21, 8)),
    ("int_exprs", (75, 14)),
    ("int_literals", (30, 0)),
    ("labels", (25, 0)),
    ("left-to-right", (95, 0)),
    ("memory_redundancy", (4, 0)),
    ("memory_trap", (5, 166)),
    ("names", (479, 0)),
    ("nop", (83, 0)),
    ("skip-stack-guard-page", (0, 0, 10)),
    ("switch", (26, 0)),
    ("traps", (0, 32)),
    ("unwind", (41, 8)),
):
    script_modules(name, invoke=counts)

for name in (
    "binary", "binary-leb128", "custom", "utf8-import-module", "utf8-import-field",
    "utf8-custom-section-id",
):
    # Check that WABT preserved even malformed and non-minimal encodings.
    cases = (fixtures / f"{name}.wast").read_text().split("(module ")[1:]
    if [data for _, data in script_modules(name)] != [module_bytes(case) for case in cases]:
        raise SystemExit(f"binary encodings differ from {name}.wast")

if remaining_scripts:
    raise SystemExit(f"untested core scripts {sorted(remaining_scripts)}")
if validation_counts != {0: 881, 1: 1650}:
    raise SystemExit(f"unexpected validation counts {validation_counts}")
print("Matched 2,527 validation cases from wg-1.0 and four execution examples")

if instance_counts != {0: 696, 1: 18, 3: 1}:
    raise SystemExit(f"unexpected instance counts {instance_counts}")
print("Matched 696 instances, 18 segment failures and one startup trap")
if linked_counts != {0: 84, 1: 77, 3: 1}:
    raise SystemExit(f"unexpected linked instance counts {linked_counts}")
print("Matched 84 linked instances, 77 link or segment failures and one startup trap")

# Reuse the execution fixtures. Every warm-up and timed run must still be correct.
benchmark("Recursive Fibonacci(20)", calls[0][1], b"10946\n", "--invoke", "fib", "20")
benchmark("Read a 64 KiB zero page", growth[3][1], b"0\n", "--invoke", "check-memory-zero", "0", "65535")
linear_bytes = (output / "linear.0.wasm").read_bytes()
benchmark("4,000 stores and loads at one address", linear_bytes, b"8002000\n",
          "--invoke", "repeat", "4000", "0", "0")
benchmark("4,000 stores with reads of untouched bytes", linear_bytes, b"0\n",
          "--invoke", "repeat", "4000", "4", "0")
benchmark("4,000 alternating stores with reads of untouched bytes", linear_bytes, b"0\n",
          "--invoke", "repeat", "4000", "8", "4")

# Start four bytes into the first page. Check the original prefix, a full
# page transition and the zero bytes after the segment on the last page.
blocks = "".join(c * 65536 for c in "abcdefghijklmnop")
bulk = linear.replace('(memory (export "mem") 1 65536)',
                      f'(memory (export "mem") 17 65536) (data (i32.const 4) "{blocks}")')
bulk_bytes = helper_module("bulk", bulk).read_bytes()
for i in range(1, 16):
    boundary = blocks[i * 65536 - 4:i * 65536 + 4].encode()
    run(bulk_bytes, 0, b"%d\n" % int.from_bytes(boundary, "little"), "--invoke", "load", str(i * 65536))
expected = b"".join(b"%d\n" % int.from_bytes(chunk, "little")
                    for chunk in (b"\x01\xff\x03\x04aaaa", b"aaaabbbb", b"pppp\0\0\0\0"))
benchmark("Load a 1 MiB data segment", bulk_bytes, expected,
          "--invoke", "load", "0", "--invoke", "load", "65536", "--invoke", "load", "1048576")
