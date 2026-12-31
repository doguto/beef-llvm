#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Generates the instruction selection patterns of X86 for FastISel from llvm/lib/Target/X86/X86.td, using bltblgen from the build.

lib/src/Target/X86/X86FastISelPredicates.bf    the predicates that depend on the subtarget and the function
lib/data/x86-fast-isel.txt                     the patterns. A line is for an opcode of SelectionDAG and the type of its operand:

  <form> <opcode> <type> <pattern> ...

The form has r for a register operand and i for an immediate one. P after it means that the immediate has to fit into 32 signed bits; such a line
goes first. The first pattern that has the right type of the result and a predicate that holds makes the instruction. A pattern is
<type of the result>:<predicate>:<instruction>:<register class>:<operands>, where the predicate is - if there is none, and the operands are the
numbers of those of the node. An operand may be copied to a register first, which is <register>=<number>. An instruction s<index> extracts a
part of a register, and has no class.

With an argument, the script reads that file instead of running bltblgen.
"""
import pathlib
import re
import subprocess
import sys

import license
import x86
from x86_symbols import ROOT, constants, convert

if len(sys.argv) > 1:
    text = pathlib.Path(sys.argv[1]).read_text()
else:
    text = subprocess.run([x86.TBLGEN, "X86.td", "-I", "../../../include", "-I", ".", "-gen-fast-isel"], cwd=x86.X86, check=True, capture_output=True, text=True).stdout
text = re.sub(r"//[^\n]*|/\*.*?\*/", "", text, flags=re.S)

predicates = {}
classes = {name.removeprefix("X86::").removesuffix("RegClassID"): value for name, value in constants.items() if name.endswith("RegClassID")}
functions = {name: body for name, body in re.findall(r"^Register (fastEmit_\w+)\([^)]*\) (?:override )?\{\n(.*?)^\}", text, re.S | re.M)}


def predicate(code):
    """The number of a condition: parts in parentheses with && between them."""
    parts = []
    for part in re.split(r"(?<=\)) && (?=\()", code):
        part = convert(part)
        if part != "true":
            parts.append(f"({part})" if "||" in part and not part.startswith("(") else part)
    code = " && ".join(parts)
    return predicates.setdefault(code, len(predicates)) if code else "-"


def patterns(body, result):
    """Reads the statements that try the instructions for a type of the result."""
    out, condition, copies = [], "-", []
    for line in (line.strip() for line in body.splitlines()):
        if match := re.fullmatch(r"if \((.*)\) \{", line):
            condition = predicate(match[1])
        elif match := re.fullmatch(r"BuildMI\(\*FuncInfo\.MBB, FuncInfo\.InsertPt, MIMD, TII\.get\(TargetOpcode::COPY\), (X86::\w+)\)\.addReg\(Op(\d)\);", line):
            copies.append(f"{constants[match[1]]}={match[2]}")
        elif match := re.fullmatch(r"return fastEmitInst_extractsubreg\((RetVT|MVT::\w+), Op0, (X86::\w+)\);", line):
            assert match[1] in ("RetVT", f"MVT::{result}")
            out.append(f"{constants['MVT::' + result]}:{condition}:s{constants[match[2]]}::0")
        elif match := re.fullmatch(r"return fastEmitInst_([ri]*)\((X86::\w+), &X86::(\w+)RegClass((?:, \w+)*)\);", line):
            operands = [name[-1] for name in match[4].split(", ")[1:]]
            assert len(operands) == len(match[1])
            out.append(f"{constants['MVT::' + result]}:{condition}:{constants[match[2]]}:{classes[match[3]]}:{','.join(copies + operands)}")
            copies = []
        elif line == "}":
            condition = "-"
        else:
            assert line in ("", "return Register();"), line
    assert not copies
    return out


def type_patterns(body):
    if match := re.match(r"  if \(RetVT\.SimpleTy != MVT::(\w+)\)\n    return Register\(\);\n", body):
        return patterns(body[match.end():], match[1])
    # One function for each type of the result.
    out = []
    cases = re.findall(r"^  *case MVT::(\w+): return (\w+)\(", body, re.M)
    assert cases and body.lstrip().startswith("switch (RetVT.SimpleTy)")
    for result, name in cases:
        out += patterns(functions[name], result)
    return out


lines = []
for form, suffix in (("i", ""), ("r", ""), ("rr", ""), ("ri", "_Predicate_i64immSExt32"), ("ri", "")):
    for opcode, name in re.findall(r"case (\w+::\w+): return (\w+)\(", functions[f"fastEmit_{form}{suffix}"]):
        for type, inner in re.findall(r"case MVT::(\w+): return (\w+)\(", functions[name]):
            lines.append(" ".join([form + ("P" if suffix else ""), str(constants[opcode]), str(constants["MVT::" + type])] + type_patterns(functions[inner])))
count = sum(line.count(":") for line in lines) // 4
instructions = len(re.findall(r"return fastEmitInst_", text))
assert count == instructions, (count, instructions)
(ROOT / "lib/data/x86-fast-isel.txt").write_text("\n".join(lines) + "\n")

out = license.lines() + ["// Generated by scripts/gen/x86_fast_isel.py from llvm/lib/Target/X86/X86.td", "using BeefLLVM.IR;", "", "namespace BeefLLVM.Target;", "",
                         "extension X86FastISel", "{", f"\tconst int cPredicates = {len(predicates)};", "",
                         "\t/// Finds out which patterns the subtarget and the function allow.", "\tvoid ComputePredicates()", "\t{"]
out += [f"\t\tmPredicates[{number}] = {code};" for code, number in predicates.items()] + ["\t}", "}"]
(ROOT / "lib/src/Target/X86/X86FastISelPredicates.bf").write_text("\n".join(out) + "\n")
