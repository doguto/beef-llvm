#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""What the generators of the x86 selection tables share: the numbers of names as they are in Beef, and predicates of patterns in Beef."""
import re

import x86

ROOT = x86.ROOT
constants = {}


def read_constants(path, prefix, pattern):
    for name, value in re.findall(pattern, (ROOT / path).read_text()):
        constants[prefix + name] = int(value)


CONST = r"const \w+ (\w+) = (\d+);"
enums = (ROOT / "lib/src/Target/X86/X86Enums.bf").read_text()
start = enums.index("static class X86RegClass")
end = enums.find("\nstatic class", start + 1)
constants.update({f"X86::{name}RegClassID": int(value) for name, value in re.findall(CONST, enums[start:end if end > 0 else None])})
# Registers, instructions and indices of subregisters share a namespace, as in C++.
for name, value in re.findall(CONST, enums[:start]):
    constants[f"X86::{name}"] = constants[f"TargetOpcode::{name}"] = int(value)
read_constants("lib/src/CodeGen/SelectionDAG/ISD.bf", "ISD::", CONST)
read_constants("lib/src/Target/X86/X86ISD.bf", "X86ISD::", CONST)
types = re.search(r"enum MVT : uint16\n\{(.*?)public", (ROOT / "lib/src/CodeGen/MVT.bf").read_text(), re.S)[1]
types = [name for name in re.findall(r"\w+", types.replace("case Invalid = 0;", "")) if name != "case"]
constants.update({f"MVT::{name}": i + 1 for i, name in enumerate(types)})
conditions = re.search(r"enum CondCode : uint8\n\{(.*?)public", (ROOT / "lib/src/CodeGen/SelectionDAG/SelectionDAGNodes.bf").read_text(), re.S)[1]
constants.update({f"ISD::{name}": i for i, name in enumerate(name for name in re.findall(r"\w+", conditions) if name != "case")})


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
