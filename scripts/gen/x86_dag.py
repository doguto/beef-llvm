#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Generates the instruction selection patterns of X86 from llvm/lib/Target/X86/X86.td, using bltblgen from the build.

lib/data/x86-dag-isel.txt                  the matcher table of SelectionDAGISel, in base64
lib/src/Target/X86/X86DAGPredicates.bf     the predicates of the patterns that depend on the subtarget and the function only

The predicates of nodes, the complex patterns and the transformations are written by hand in X86DAGMatcher.bf. The script
stops when their list changes. With an argument, it reads that file instead of running bltblgen.
"""
import base64
import hashlib
import os
import pathlib
import re
import subprocess
import sys

import license

ROOT = pathlib.Path(__file__).resolve().parents[2]
TOOLCHAIN = pathlib.Path(os.environ.get("BEEF_LLVM_TOOLCHAIN", ROOT / ".toolchain"))
LLVM = TOOLCHAIN / "llvm-project/llvm"
X86 = LLVM / "lib/Target/X86"
TBLGEN = pathlib.Path(os.environ.get("BLTBLGEN", ROOT / "build/Release_Linux64/bltblgen/bltblgen"))
# Of the code of the node predicates, complex patterns and transformations that X86DAGMatcher.bf follows.
HANDWRITTEN = "4ba58ed0481c3a68"

if len(sys.argv) > 1:
    text = pathlib.Path(sys.argv[1]).read_text()
else:
    text = subprocess.run([TBLGEN, "X86.td", "-I", "../../../include", "-I", ".", "-gen-dag-isel"], cwd=X86, check=True, capture_output=True, text=True).stdout

header = (LLVM / "include/llvm/CodeGen/SelectionDAGISel.h").read_text()
constants = {}
body = re.sub(r"//.*", "", re.search(r"enum BuiltinOpcodes \{(.*?)\};", header, re.S)[1])
opcodes = [name.strip() for name in body.split(",") if name.strip()]
constants.update({name: i for i, name in enumerate(opcodes)})
for name, value in re.findall(r"(OPFL_\w+) *= *([^,/]+?)\s*(?:,|//|\n)", header):
    constants[name] = eval(value)


def read_constants(path, prefix, pattern):
    for name, value in re.findall(pattern, (ROOT / path).read_text()):
        constants[prefix + name] = int(value)


CONST = r"const \w+ (\w+) = (\d+);"
x86 = (ROOT / "lib/src/Target/X86/X86Enums.bf").read_text()
start = x86.index("static class X86RegClass")
end = x86.find("\nstatic class", start + 1)
constants.update({f"X86::{name}RegClassID": int(value) for name, value in re.findall(CONST, x86[start:end if end > 0 else None])})
# Registers, instructions and indices of subregisters share a namespace, as in C++.
for name, value in re.findall(CONST, x86[:start]):
    constants[f"X86::{name}"] = constants[f"TargetOpcode::{name}"] = int(value)
read_constants("lib/src/CodeGen/SelectionDAG/ISD.bf", "ISD::", CONST)
read_constants("lib/src/Target/X86/X86ISD.bf", "X86ISD::", CONST)
types = re.search(r"enum MVT : uint16\n\{(.*?)public", (ROOT / "lib/src/CodeGen/MVT.bf").read_text(), re.S)[1]
types = [name for name in re.findall(r"\w+", types.replace("case Invalid = 0;", "")) if name != "case"]
constants.update({f"MVT::{name}": i + 1 for i, name in enumerate(types)})
conditions = re.search(r"enum CondCode : uint8\n\{(.*?)public", (ROOT / "lib/src/CodeGen/SelectionDAG/SelectionDAGNodes.bf").read_text(), re.S)[1]
constants.update({f"ISD::{name}": i for i, name in enumerate(name for name in re.findall(r"\w+", conditions) if name != "case")})

table = text[text.index("MatcherTable[] = {") + len("MatcherTable[] = {"):]
size = int(re.search(r"\}; // Total Array size is (\d+) bytes", table)[1])
table = table[:table.index("\n  }; // Total")]
# The type is in a comment where its number needs two bytes; check it against ours.
for name, low, high in re.findall(r"/\*(MVT::\w+)\*/(\d+)\|128,(\d+)", table):
    assert constants[name] == int(low) + (int(high) << 7), name
table = re.sub(r"/\*.*?\*/|//[^\n]*", "", table, flags=re.S)
data = bytearray()
for item in re.findall(r"TARGET_VAL\([^)]*\)|[^,\s][^,]*", table):
    item = item.strip()
    if not item:
        continue
    wide = item.startswith("TARGET_VAL(")
    if wide:
        item = item[len("TARGET_VAL("):-1]
    value = 0
    for part in item.split("|"):
        part = part.strip()
        value |= int(part) if part.isdigit() else constants[part]
    if wide:
        data += bytes([value & 255, value >> 8])
    else:
        data.append(value)
assert len(data) == size, (len(data), size)
(ROOT / "lib/data/x86-dag-isel.txt").write_text(base64.b64encode(data).decode())


def function(name, following):
    part = text[text.index(f"DAGISEL_CLASS_COLONCOLON {name}("):]
    return part[:part.index(following)]


handwritten = "".join(function(name, "\n#endif // GET_DAGISEL_BODY") for name in ("CheckNodePredicate", "CheckComplexPattern", "RunSDNodeXForm"))
digest = hashlib.sha256(re.sub(r"\s+", " ", handwritten).encode()).hexdigest()[:16]
if digest != HANDWRITTEN:
    sys.exit(f"The predicates of nodes, complex patterns or transformations changed ({digest}): update X86DAGMatcher.bf and then HANDWRITTEN")

RULES = [
    (r"Subtarget->getFrameLowering\(\)->hasFP\(\*MF\)", "HasFramePointer"),
    (r"!Subtarget->isTargetWin64\(\) \|\|HasFramePointer", "!mSubtarget.IsTargetWin64 || HasFramePointer"),
    (r"Subtarget->isCallingConvWin64\(MF->getFunction\(\)\.getCallingConv\(\)\)", "mSubtarget.IsCallingConvWin64(Source.mCallingConv)"),
    (r"MF->getFunction\(\)\.getCallingConv\(\) (==|!=) CallingConv::HiPE", r"Source.mCallingConv \1 CallingConv.cHiPE"),
    (r"MF->getFunction\(\)\.getParent\(\)->getModuleFlag\(\"import-call-optimization\"\)", "ImportCallOptimization"),
    (r"MF->getFunction\(\)\.hasMinSize\(\)", "Source.HasMinSize"),
    (r"Subtarget->getTargetTriple\(\)\.isX32\(\)", "mSubtarget.IsX32"),
    (r"TM\.isPositionIndependent\(\)", "mTM.IsPositionIndependent"),
    (r"TM\.getCodeModel\(\) == CodeModel::(\w+)", r"(mTM.mCodeModel == .\1)"),
    (r"shouldOptForSize\(MF\)", "mOptForSize"),
    (r"Subtarget->(\w)(\w*)\(\)", lambda m: f"mSubtarget.{m[1].upper()}{m[2]}"),
]


def convert(code):
    for pattern, replacement in RULES:
        code = re.sub(pattern, replacement, code)
    code = re.sub(r"(?<!\w)\((!?[\w.]+)\)(?!\.)", r"\1", code)
    code = re.sub(r"\|\|(?=\()", "|| ", code)
    assert "->" not in code and "::" not in code, code
    return code


cases = re.findall(r"case (\d+): return (.*);", function("CheckPatternPredicate", "\n#endif // GET_DAGISEL_BODY"))
assert [int(number) for number, _ in cases] == list(range(len(cases)))
out = license.lines() + ["// Generated by scripts/gen/x86_dag.py from llvm/lib/Target/X86/X86.td", "using BeefLLVM.IR;", "", "namespace BeefLLVM.Target;", "",
                         "extension X86DAGToDAGISel", "{", f"\tconst int cPatternPredicates = {len(cases)};", "",
                         "\t/// Finds out which patterns the subtarget and the function allow.", "\tvoid ComputePatternPredicates()", "\t{"]
out += [f"\t\tmPatternPredicates[{number}] = {convert(code)};" for number, code in cases] + ["\t}", "}"]
(ROOT / "lib/src/Target/X86/X86DAGPredicates.bf").write_text("\n".join(out) + "\n")
