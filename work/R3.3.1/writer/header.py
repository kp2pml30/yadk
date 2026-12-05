"""Constant parts of the writer's ELF header: bytes 0..95 and 112..119 (p_filesz/p_memsz are computed in the logic)."""
import struct

BASE = 0x400000
ENTRY = BASE + 64 + 56


def ehdr_prefix():
    ident = b'\x7fELF' + bytes([2, 1, 1, 0]) + bytes(8)
    ehdr = ident + struct.pack('<HHIQQQIHHHHHH', 2, 0x3E, 1, ENTRY, 64, 0, 0, 64, 56, 1, 0, 0, 0)
    phdr_head = struct.pack('<IIQQQ', 1, 5, 0, BASE, BASE)
    data = ehdr + phdr_head
    assert len(data) == 96
    return data


def align_tail():
    return struct.pack('<Q', 0x1000)
