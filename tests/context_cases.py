# SPDX-License-Identifier: Apache-2.0
"""Module bytes exercised by both the Rattle CLI and the Coq context proof."""

header = b"\0asm\x01\0\0\0"
custom = b"\x00\x01\x00"


def small_section(section_id, body):
    # All callers use short payloads with single-byte lengths.
    assert len(body) < 128
    return bytes([section_id, len(body)]) + body


# Boundaries between UTF-8 lengths and on either side of the surrogate gap.
scalars = (0, 0x7f, 0x80, 0x7ff, 0x800, 0xd7ff, 0xe000, 0xffff, 0x10000, 0x10ffff)
scalar_boundaries = "".join(map(chr, scalars)).encode()
name_cases = (
    (scalar_boundaries, 0), (scalar_boundaries[:-1], 1),
    (b"\xed\xa0\x80", 1), (b"\xed\xbf\xbf", 1),  # surrogate range
    (b"\xf4\x90\x80\x80", 1), (b"\xf0\x8f\xbf\xbf", 1),
)


# One populated section of every kind. The import occupies function index 0.
payloads = [
    "01 600000", "01 03656e76 0166 00 00", "01 00", "01 70 00 01", "01 00 01",
    "01 7f00 41000b", "01 0166 00 01", "01", "01 00 41000b 01 01",
    "01 04 00 1000 0b", "01 00 41000b 02 4869",
]
parts = [small_section(i, bytes.fromhex(payload)) for i, payload in enumerate(payloads, 1)]
whole = header + custom + custom.join(parts) + custom

# A single () -> () start function whose only instruction is unreachable.
trapping_start = (header + parts[0] + parts[2] + small_section(8, b"\0")
                  + small_section(10, bytes.fromhex("01 03 00 00 0b")))

# Index zero has the opposite outcome. A relay forwards function one
# as its sole export, then a consumer starts at import zero.
def start_provider(first, second):
    def body(code):
        # One i64 local also exercises default local initialization.
        payload = b"\x01\x01\x7e" + code + b"\x0b"
        return bytes([len(payload)]) + payload

    types = small_section(1, bytes.fromhex("02 600000 6000017f"))
    functions = small_section(3, bytes.fromhex("03 00 00 01"))
    globals_ = small_section(6, bytes.fromhex("01 7f01 41000b"))
    exports = small_section(7, bytes.fromhex("02 0166 00 01 0167 00 02"))
    getter = bytes.fromhex("04 00 2300 0b")
    code = small_section(10, b"\x03" + body(first) + body(second) + getter)
    return header + types + functions + globals_ + exports + code


start_cases = [
    start_provider(b"", b"\x01\x00\x0f"),
    start_provider(b"\x00", b"\x01\x01\x0f\x00"),
    start_provider(b"\x00", b"\x01"),
]
# Two writes before termination. The final write of 7 must never run.
writes = bytes.fromhex("4101 2400 01 412a 2400")
skipped = bytes.fromhex("4107 2400")
write_trap = start_provider(b"", writes + b"\x00" + skipped)
write_return = start_provider(b"\x00", writes + b"\x0f" + skipped)
start_relay = header + parts[0] + parts[1] + small_section(7, bytes.fromhex("01 0166 00 00"))
imported_start = (header + parts[0] + small_section(2, bytes.fromhex("01 0162 0166 00 00"))
                  + small_section(8, b"\0"))

# env.f adds its argument to the provider's global, stores its low byte
# at zero and either traps or returns the byte. The caller writes byte one.
def updating_provider(trap):
    types = small_section(1, bytes.fromhex("02 60017f017f 6000017f"))
    functions = small_section(3, bytes.fromhex("03 00 01 01"))
    memory = small_section(5, bytes.fromhex("01 0001"))
    globals_ = small_section(6, bytes.fromhex("01 7f01 41010b"))
    exports = small_section(7, bytes.fromhex("04 0166 0000 0167 0001 0172 0002 016d 0200"))
    update = (bytes.fromhex("00 2000 2300 6a 2400 4100 2300 3a0000")
              + (b"\x00" if trap else b"") + bytes.fromhex("4100 2d0000 0f 0b"))
    getters = bytes.fromhex("04 00 2300 0b 07 00 4100 280200 0b")
    code = small_section(10, bytes([3, len(update)]) + update + getters)
    return header + types + functions + memory + globals_ + exports + code


# The caller's own global zero contains 7. The imported function must use 1.
def calling_start(indirect=False):
    # The indirect variant takes one back edge, then uses the old page count
    # returned by memory.grow as the address for the caller's store.
    body = bytes.fromhex("01 017f 4101 2100 0340 2000 4100 2100 0d00 0b"
                         " 4100 4000 4129 4100 110000 3a0000 0b" if indirect else
                         "00 4101 4129 1000 3a0000 0b")
    return (header + small_section(1, bytes.fromhex("02 60017f017f 600000"))
            + small_section(2, bytes.fromhex("02 03656e76 0166 0000 03656e76 016d 020001"))
            + small_section(3, bytes.fromhex("01 01"))
            + (small_section(4, bytes.fromhex("01 700001")) if indirect else b"")
            + small_section(6, bytes.fromhex("01 7f01 41070b"))
            + small_section(7, bytes.fromhex("01 0167 0300"))
            + small_section(8, b"\x01")
            + (small_section(9, bytes.fromhex("01 00 41000b 01 00")) if indirect else b"")
            + small_section(10, bytes([1, len(body)]) + body))


# Every payload starts with either a one-entry vector or start index 1.
# Use the full five bytes for this field and its enclosing size. The
# type section additionally ends in two padded zero-length vectors.
padded_zero = b"\x80\x80\x80\x80\x00"
padded_parts = []
for number, part in enumerate(parts, 1):
    assert part[2] == 1
    rest = b"\x60" + padded_zero * 2 if number == 1 else part[3:]
    body = b"\x81" + padded_zero[1:] + rest
    padded_parts.append(bytes([number, 128 + len(body)]) + padded_zero[1:] + body)
padded_whole = header + custom + custom.join(padded_parts) + custom

table_import = b"\x00\x00\x01\x70\x00\x00"
memory_import = b"\x00\x00\x02\x00\x00"
resources = (
    ("--tables", 4, b"\x70", table_import, memory_import, b"(table 0 1 funcref)\n"),
    ("--memories", 5, b"", memory_import, table_import, b"(memory 0 1)\n"),
)


def resource_section(section_id, element):
    return small_section(section_id, b"\x01" + element + b"\x01\x00\x01")


constants = bytes.fromhex(
    "04 7f 00 41 ff7f 0b 7e 01 42 00 0b "
    "7d 00 43 0b000080 0b 7c 01 44 010000000000f87f 0b"
)

# Ignore non-global imports in the index space. Mutable globals still occupy a slot.
global_prefix = header + small_section(2, bytes.fromhex("03 0000037f01 0000020000 0000037e00"))
global_get = global_prefix + small_section(6, bytes.fromhex("01 7e01 23 8100 0b"))
bad_globals = [global_prefix + small_section(6, bytes.fromhex(bad)) + custom for bad in (
    "", "00 00", "01 7f02 4100 0b", "01 7b00 4100 0b", "01 7f00 4200 0b",
    "01 7f00 4100", "01 7f00 0b", "01 7f00 4100 4101 0b", "01 7f00 6a 0b",
    "01 7d00 43000000 0b", "01 7c00 4400000000000000 0b",
    "01 7f00 2300 0b", "01 7f00 2301 0b", "01 7e00 2302 0b",
    "02 7f00 4100 0b 7f00 2302 0b", "01 7f00 238080808010 0b",
)]

# The imported function, table, memory and immutable global all have index
# zero. The offsets use that global even with a local global in scope.
imported_context = (
    header + parts[0]
    + small_section(2, bytes.fromhex("04 00000000 000001700001 0000020001 0000037f00"))
    + parts[5]
    + small_section(7, bytes.fromhex("04 01660000 01740100 016d0200 01670301"))
    + small_section(8, b"\x00")
    + small_section(9, bytes.fromhex("01 00 23000b 01 00"))
    + small_section(11, bytes.fromhex("01 00 23000b 02 00ff"))
)

# Keep the enclosing sizes and all unrelated section payloads valid.
bad_sections = [
    header + b"".join(parts[:i - 1]) + small_section(i, bytes.fromhex(payload)) + b"".join(parts[i:])
    for i, payload in (
        (7, "02 01660000 01660200"),  # Same name across different export kinds.
        (7, "01 01660400"),           # Unknown export kind.
        (7, "01 01660002"),           # Function index past the imported and local functions.
        (8, "02"),                    # Missing start function.
        (9, "01 00 41000b 01 02"),    # Missing element function.
        (11, "01 00 23000b 00"),      # Only a locally defined global exists.
    )
]
# A well-formed function with a parameter cannot serve as the start function.
bad_sections.append(header + small_section(1, bytes.fromhex("01 60017f00")) + parts[1] + b"\x08\x01\x00")

# A provider, a re-export of all four kinds, and a writer. Load the
# provider twice so the chosen addresses are all nonzero.
returns_i32 = small_section(1, bytes.fromhex("01 6000017f"))
four_exports = small_section(7, bytes.fromhex("04 01660000 01740100 016d0200 01670300"))
# f reads the provider's byte at offset 0.
origin = (header + returns_i32 + parts[2] + parts[3] + parts[4] + parts[5]
          + four_exports + small_section(10, bytes.fromhex("01 07 00 4100 2d0000 0b")))


def four_imports(name):
    fields = [bytes.fromhex(x) for x in ("01660000", "017401700001", "016d020001", "0167037f00")]
    return small_section(2, b"\x04" + b"".join(b"\x01" + name + field for field in fields))


relay = header + returns_i32 + four_imports(b"a") + four_exports
# Install f in table[g], store 42 in memory[g], then call through the table.
indirect_writer = (
    header + returns_i32 + four_imports(b"b") + parts[2] + parts[6]
    + small_section(9, bytes.fromhex("01 00 23000b 01 00"))
    + small_section(10, bytes.fromhex("01 07 00 2300 110000 0b"))
    + small_section(11, bytes.fromhex("01 00 23000b 01 2a"))
)

# Change only the global import. The three variants request a missing
# provider, an absent name and a function as a global, respectively.
missing_imports = [
    indirect_writer.replace(b"b\x01g", pair)
    for pair in (b"x\x01g", b"b\x01x", b"b\x01f")
]
