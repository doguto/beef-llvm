#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Generates lib/data/x86-fold-tables.txt from llvm/lib/Target/X86/X86.td, using bltblgen from the build.

It says which x86 instructions take a register from or put it to memory instead. A line starts a table with its name, and goes on with
its entries "<instruction with registers> <instruction with memory> <flags>", where instructions are the numbers of their names and each
is given as the difference to the one of the entry before. The flags are those of llvm/Support/X86FoldTablesUtils.h. "BroadcastSize2"
and "BroadcastSize3" come from llvm/lib/Target/X86/X86InstrFoldTables.cpp.
"""
import pathlib
import re
import tempfile

import x86

FLAGS = {"TB_NO_REVERSE": 1 << 3, "TB_NO_FORWARD": 1 << 4, "TB_FOLDED_LOAD": 1 << 5, "TB_FOLDED_STORE": 1 << 6, "TB_ALIGN_1": 0, "TB_ALIGN_16": 4 << 7,
         "TB_ALIGN_32": 5 << 7, "TB_ALIGN_64": 6 << 7, "TB_BCAST_W": 1 << 10, "TB_BCAST_D": 2 << 10, "TB_BCAST_Q": 3 << 10, "TB_BCAST_SS": 4 << 10,
         "TB_BCAST_SD": 5 << 10, "TB_BCAST_SH": 6 << 10, "0": 0}


def main():
    with tempfile.TemporaryDirectory() as directory:
        x86.tblgen(directory, "fold.inc", "-gen-x86-fold-tables", "-asmwriternum=1")
        text = (pathlib.Path(directory) / "fold.inc").read_text()
    text += (x86.X86 / "X86InstrFoldTables.cpp").read_text()
    names = (x86.ROOT / "lib/data/x86-instruction-names.txt").read_text().split()
    opcode = {name: number for number, name in enumerate(names)}
    lines = []
    for name, body in re.findall(r"X86FoldTableEntry (\w+)\[\] = \{(.*?)\n\};", text, re.S):
        entries, last = [], (0, 0)
        for key, target, flags in re.findall(r"\{\s*X86::(\w+),\s*X86::(\w+),\s*([^}]*?)\s*\}", body):
            now = opcode[key], opcode[target]
            entries.append("%d %d %d" % (now[0] - last[0], now[1] - last[1], sum(FLAGS[flag.strip()] for flag in flags.split("|"))))
            last = now
        assert entries
        lines.append("%s %s" % (name.replace("Table", ""), " ".join(entries)))
    (x86.ROOT / "lib/data/x86-fold-tables.txt").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
