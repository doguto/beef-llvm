#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Generates lib/data/x86-instr-mapping.txt from llvm/lib/Target/X86/X86.td, using bltblgen from the build.

It says which x86 instructions have a variant that does the same. A line starts a table with its name, and goes on with its entries
"<instruction>:<variant>", which are numbers of their names. A feature that the variant needs follows after another colon.
"""
import pathlib
import re
import tempfile

import x86


def main():
    with tempfile.TemporaryDirectory() as directory:
        x86.tblgen(directory, "map.inc", "-gen-x86-instr-mapping")
        text = (pathlib.Path(directory) / "map.inc").read_text()
    names = (x86.ROOT / "lib/data/x86-instruction-names.txt").read_text().split()
    opcode = {name: number for number, name in enumerate(names)}
    feature = {}
    for cases, name in re.findall(r"((?:\s*case X86::\w+:)+)\s*return Subtarget->has(\w+)\(\);", text):
        feature.update((case, name) for case in re.findall(r"X86::(\w+)", cases))
    lines = []
    for name in ("CompressEVEX", "NFTransform", "ND2NonND"):
        body = re.search(r"X86TableEntry X86%sTable\[\] = \{(.*?)\n\};" % name, text, re.S)[1]
        entries = [":".join([str(opcode[key]), str(opcode[target])] + ([feature[target]] if name == "CompressEVEX" and target in feature else []))
                   for key, target in re.findall(r"\{\s*X86::(\w+),\s*X86::(\w+)\s*\}", body)]
        assert entries
        lines.append(" ".join([name] + entries))
    (x86.ROOT / "lib/data/x86-instr-mapping.txt").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
