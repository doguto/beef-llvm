#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Generates lib/data/x86-execution-domains.txt from llvm/lib/Target/X86/X86ReplaceableInstrs.def.

It lists x86 instructions that do the same in different execution domains. A line starts a table with its name, and goes on with its rows of the
instructions for floats, doubles, and integers of 32 and, if there are four in a row, of 64 bits, separated by commas. 0 stands for none.
"""
import re

import x86


def main():
    text = re.sub(r"//.*", "", (x86.X86 / "X86ReplaceableInstrs.def").read_text())
    names = (x86.ROOT / "lib/data/x86-instruction-names.txt").read_text().split()
    opcode = {name: number for number, name in enumerate(names)}
    lines = []
    for name, body in re.findall(r"uint16_t Replaceable(\w+)\[\]\[\d\] = \{(.*?)\n\};", text, re.S):
        rows = [",".join(str(opcode.get(part.strip().replace("INSTRUCTION_LIST_END", "PHI"), "?")) for part in row.split(",")) for row in re.findall(r"ENTRY\(([^)]*)\)", body)]
        assert rows and "?" not in "".join(rows)
        lines.append(" ".join([name] + rows))
    assert len(lines) == 10
    (x86.ROOT / "lib/data/x86-execution-domains.txt").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
