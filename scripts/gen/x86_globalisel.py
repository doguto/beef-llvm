#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Generates the instruction selection rules of X86 for GlobalISel from llvm/lib/Target/X86/X86.td, using bltblgen from the build.

lib/data/x86-global-isel.txt                      the match table, in base64
lib/src/CodeGen/GlobalISel/GIMatchOpcode.bf       the commands of match tables
lib/src/Target/X86/GISel/X86MatchTableFeatures.bf the types and the conditions of the rules
lib/data/x86-prelegalizer-combiner.txt            the match table of the combiner in front of the legalizer

The predicates of instructions and immediates are written by hand in X86InstructionSelectorMatcher.bf, the predicates and the
actions of the combiner in X86PreLegalizerCombiner.bf. The script stops when their list changes. With two arguments, it reads
those files instead of running bltblgen for the rules of the selector and of the combiner.
"""
import base64
import hashlib
import os
import pathlib
import re
import subprocess
import sys

import license
from x86_symbols import constants, convert

ROOT = pathlib.Path(__file__).resolve().parents[2]
TOOLCHAIN = pathlib.Path(os.environ.get("BEEF_LLVM_TOOLCHAIN", ROOT / ".toolchain"))
LLVM = TOOLCHAIN / "llvm-project/llvm"
TBLGEN = pathlib.Path(os.environ.get("BLTBLGEN", ROOT / "build/Release_Linux64/bltblgen/bltblgen"))
# Of the code of the predicates that X86InstructionSelectorMatcher.bf follows.
HANDWRITTEN = "ec1e63cd8ae6c98e"
# The same for X86PreLegalizerCombiner.bf.
COMBINER_HANDWRITTEN = "d47ad63785356d69"


def rules(index, *options):
    if len(sys.argv) > index:
        return pathlib.Path(sys.argv[index]).read_text()
    return subprocess.run([TBLGEN, "X86.td", "-I", "../../../include", "-I", ".", *options], cwd=LLVM / "lib/Target/X86", check=True,
                          capture_output=True, text=True).stdout


def check(handwritten, expected, name, file):
    digest = hashlib.sha256(re.sub(r"\s+", " ", handwritten).encode()).hexdigest()[:16]
    if digest != expected:
        sys.exit(f"The predicates changed ({digest}): update {file} and then {name}")


text = rules(1, "-gen-global-isel")


def enumerators(body):
    return [name for name in re.findall(r"\w+", re.sub(r"//.*|= *[^,]*", "", body))]


def enums(code):
    return [enumerators(body) for body in re.findall(r"\nenum(?: \w+ : \w+)? \{(.*?)\n\}", code, re.S)]


# The numbers of names, first those that are the same in upstream and here.
header = (LLVM / "include/llvm/CodeGen/GlobalISel/GIMatchTableExecutor.h").read_text()
opcodes = enumerators(re.sub(r"//.*", "", re.search(r"\nenum \{(\s*(?:///[^\n]*\s*)*GIM_Try.*?)\n\};", header, re.S)[1]))
short = [re.sub(r"^GI(M|R|U)_", "", name) for name in opcodes]
assert len(set(short)) == len(short)
constants.update({name: i for i, name in enumerate(opcodes)})
code = text[text.index("#ifdef GET_GLOBALISEL_IMPL"):]
features = []
for names in enums(code):
    if names[0].endswith("Bit"):
        features = names
    first = 1 if names[0].startswith("GICXXPred") else 0
    constants.update({name: i + first for i, name in enumerate(names)})
for line in (ROOT / "lib/data/intrinsics.txt").read_text().split("\n"):
    fields = line.split(" ")
    if fields[0] == "I" and len(fields) > 6:
        constants["Intrinsic::" + fields[1][len("llvm."):].replace(".", "_")] = int(fields[6])


def beef_enum(path, name, prefix):
    body = re.search(r"enum %s\b[^{]*\{(.*?)\n\}" % name, (ROOT / path).read_text(), re.S)[1]
    constants.update({prefix + item: int(value, 0) for item, value in re.findall(r"(\w+) = (0x[0-9A-Fa-f]+|\d+)", body)})


beef_enum("lib/src/CodeGen/MachineOperand.bf", "RegState", "RegState::")
constants.update({"AtomicOrdering::NotAtomic": 0, "AtomicOrdering::Unordered": 1, "CmpInst::ICMP_SGT": 22})

def write_table(code, path):
    table = code[code.index("MatchTable0[] = {") + len("MatchTable0[] = {"):]
    end = re.search(r"\n[^\n]*\}; // Size: (\d+) bytes", table)
    table = table[:end.start()]
    offsets = [(int(m[1]), m.start()) for m in re.finditer(r"\n     /\* *(\d+) \*/", table)]
    data = bytearray()
    for i, (offset, start) in enumerate(offsets):
        assert offset == len(data), (offset, len(data))
        line = re.sub(r"/\*.*?\*/", "", table[start:offsets[i + 1][1] if i + 1 < len(offsets) else None], flags=re.S)
        line = re.sub(r"//.*", "", line)
        for wide, argument, plain in re.findall(r"GIMT_Encode(\d)\(((?:[^()]|\([^()]*\))*)\)|([^,\s][^,]*)", line):
            value = re.sub(r"\(?uint8_t\)?|\(u?int\d+_t\)", "", argument if wide else plain).strip()
            value = re.sub(r"\b(\d+)[uUlL]+\b", r"\1", value)
            value = re.sub(r"\b[A-Za-z_]\w*(?:::\w+)*", lambda m: str(constants[m[0]]), value)
            size = int(wide or 1)
            data += (eval(value) & ((1 << 8 * size) - 1)).to_bytes(size, "little")
    assert len(data) == int(end[1])
    (ROOT / path).write_text(base64.b64encode(data).decode())


write_table(code, "lib/data/x86-global-isel.txt")
handwritten = code[code.index("// ComplexPattern predicates."):code.index("::selectImpl(")]
check(handwritten, HANDWRITTEN, "HANDWRITTEN", "X86InstructionSelectorMatcher.bf")

out = license.lines() + ["// Generated by scripts/gen/x86_globalisel.py from llvm/include/llvm/CodeGen/GlobalISel/GIMatchTableExecutor.h", "namespace BeefLLVM.CodeGen;",
                         "", "/// The commands of match tables.", "enum GIMatchOpcode : uint8", "{"]
row = "\tcase "
for name in short:
    if len(row) + len(name) > 150:
        out.append(row.rstrip())
        row = "\t\t"
    row += name + ", "
out += [row.rstrip(", ") + ";", "}"]
(ROOT / "lib/src/CodeGen/GlobalISel/GIMatchOpcode.bf").write_text("\n".join(out) + "\n")

types = re.findall(r"LLT::(.*?),\n", code[code.index("TypeObjects[] = {"):code.index("SubtargetFeatureBits")])
types = [re.sub(r"vector\(ElementCount::getFixed\((\d+)\), (?:LLT::scalar\()?(\d+)\)?\)", r".Vector(\1, \2)", re.sub(r"^scalar", ".Scalar", each)) for each in types]
assert len(types) == int(re.search(r"NumTypeObjects = (\d+)", code)[1])
sets = re.findall(r"\n  \{(.*?)\},?", code[code.index("FeatureBitsets[] {"):code.index("// ComplexPattern predicates.")])
conditions = []
for function in ("computeAvailableModuleFeatures", "computeAvailableFunctionFeatures"):
    part = code[code.index(function + "(const X86Subtarget *Subtarget" + (")" if "Module" in function else "")):]
    conditions += re.findall(r"  if \((.*)\)\n    Features\.set\((\w+)\);", part[:part.index("return Features")])
assert len({name for _, name in conditions}) == len(features)
out = license.lines() + ["// Generated by scripts/gen/x86_globalisel.py from llvm/lib/Target/X86/X86.td", "using BeefLLVM.CodeGen;", "using BeefLLVM.IR;", "",
                         "namespace BeefLLVM.Target;", "", "extension X86InstructionSelector", "{", "\t/// The types that the match table has numbers for.",
                         f"\tstatic LLT[{len(types)}] sTypeObjects = .("]
out += ["\t\t" + ", ".join(types[i:i + 10]) + ("," if i + 10 < len(types) else ");") for i in range(0, len(types), 10)]
width = max(len(re.findall(r"\w+", each)) for each in sets)
out += ["", f"\tconst int cFeatures = {len(features)};", f"\tconst int cFeatureSetSize = {width};",
        "\t/// The features that a rule needs, cFeatureSetSize numbers for each set of them. 255 stands for nothing.",
        f"\tstatic uint8[{len(sets)} * cFeatureSetSize] sFeatureSets = .("]
row = "\t\t"
for i, each in enumerate(sets):
    numbers = [constants[name] for name in re.findall(r"\w+", each)]
    text = ", ".join(map(str, numbers + [255] * (width - len(numbers)))) + (",  " if i + 1 < len(sets) else ");")
    if len(row) + len(text) > 150:
        out.append(row.rstrip())
        row = "\t\t"
    row += text
out += [row, "", "\t/// Finds out what the subtarget and the function allow.", "\tvoid ComputeFeatures()", "\t{"]
for condition, name in conditions:
    condition = re.sub(r"shouldOptForSize\(MF\)", "mOptForSize", condition)
    condition = condition.replace("Subtarget->getFrameLowering()->hasFP(*MF)", "HasFramePointer").replace("||", "|| ").replace("||  ", "|| ")
    out.append(f"\t\tmFeatures[{constants[name]}] = {convert(condition)};")
out += ["\t}", "}"]
(ROOT / "lib/src/Target/X86/GISel/X86MatchTableFeatures.bf").write_text("\n".join(out) + "\n")

combiner = rules(2, "-gen-global-isel-combiner", "-combiners=X86PreLegalizerCombiner")
combiner = combiner[combiner.index("#ifdef GET_GICOMBINER_IMPL"):]
for names in enums(combiner):
    first = 1 if names and names[0].startswith("GICXX") else 0
    constants.update({name: i + first for i, name in enumerate(names)})
flags = re.search(r"enum Flags\b[^{]*\{(.*?)\n\t\}", (ROOT / "lib/src/CodeGen/MachineInstr.bf").read_text(), re.S)[1]
constants["MachineInstr::FmNsz"] = 1 << int(re.search(r"\bFmNsz = 1 << (\d+)", flags)[1])
write_table(combiner, "lib/data/x86-prelegalizer-combiner.txt")
handwritten = combiner[combiner.index("::testMIPredicate_MI("):combiner.index("::testSimplePredicate(")]
handwritten += combiner[combiner.index("::runCustomAction("):combiner.index("Unknown Apply Action")]
check(handwritten, COMBINER_HANDWRITTEN, "COMBINER_HANDWRITTEN", "X86PreLegalizerCombiner.bf")
