#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Generates the scheduling models of X86 from llvm/lib/Target/X86/X86.td, using bltblgen from the build.

lib/src/Target/X86/X86SchedPredicates.bf    the conditions that decide between scheduling classes of variable instructions
lib/data/x86-schedule.txt
  I <3 hex digits for each instruction>                 the scheduling class of the instructions, in the order of their numbers
  M <name> <processor> <issue width> <size of the buffer of micro operations> <size of that for loops>
    <latency of loads> <high latency> <penalty of mispredictions> <schedules after allocation>    model; the rest belongs to it
  R <name> <units> <super resource> <size of buffer> <sub-units,...>                  resource, from 1
  D <micro operations> <flags> <resource:release:acquire,...> <cycles:write,...> <use:write:cycles,...>
                                                        description of scheduling classes, from 1; the flags are 1 for the begin and 2 for the end of a group
  V <condition:class,...>                               a description of a class that depends on the instruction; the last condition is 0, which always holds
  C <3 hex digits for each scheduling class>            the description of the classes, in the order of their numbers; 0 for classes without one
"""
import os
import pathlib
import re
import subprocess

import license

ROOT = pathlib.Path(__file__).resolve().parents[2]
TOOLCHAIN = pathlib.Path(os.environ.get("BEEF_LLVM_TOOLCHAIN", ROOT / ".toolchain"))
X86 = TOOLCHAIN / "llvm-project/llvm/lib/Target/X86"
TBLGEN = pathlib.Path(os.environ.get("BLTBLGEN", ROOT / "build/Release_Linux64/bltblgen/bltblgen"))
INVALID, VARIANT = 8191, 8190
# From llvm/include/llvm/MC/MCSchedule.h.
DEFAULTS = {"IssueWidth": 1, "MicroOpBufferSize": 0, "LoopMicroOpBufferSize": 0, "LoadLatency": 4, "HighLatency": 10, "MispredictPenalty": 10}


def tblgen(action):
    return subprocess.run([TBLGEN, "X86.td", "-I", "../../../include", "-I", ".", action], cwd=X86, check=True, capture_output=True, text=True).stdout


def initializer(text, start):
    body = text[text.index(start) + len(start):]
    return body[:body.index("\n};")]


def rows(text, start):
    """The numbers in the rows of a C++ table, without the first one, which stands for nothing."""
    body = re.sub(r"DBGFIELD\([^)]*\)|/\*.*?\*/", "", initializer(text, start))
    return [[int(item == "true") if item in ("false", "true") else int(item) for item in re.findall(r"-?\w+", row)]
            for row in re.findall(r"^\s*\{(.*?)\}", body, re.M)]


def joined(items):
    return ",".join(":".join(map(str, item)) for item in items) or "-"


subtarget, instructions = tblgen("-gen-subtarget"), tblgen("-gen-instr-info")
numbers = [(int(number), int(sched_class)) for number, sched_class in
           re.findall(r"^\s*\{ (\d+),\t\d+,\t\d+,\t\d+,\t(\d+),", initializer(instructions, "X86Descs = {"), re.M)]
numbers.sort()
assert [number for number, _ in numbers] == list(range(len(numbers)))
data = ["I " + "".join(f"{sched_class:03x}" for _, sched_class in numbers)]

writes = rows(subtarget, "X86WriteProcResTable[] = {")
latencies = rows(subtarget, "X86WriteLatencyTable[] = {")
advances = rows(subtarget, "X86ReadAdvanceTable[] = {")

# How classes with variants are resolved, by processor and class.
resolver = subtarget[subtarget.index("::resolveSchedClass(unsigned SchedClass"):]
resolver = resolver[:resolver.index("report_fatal_error")]
conditions, variants = {}, {}
for sched_class, body in re.findall(r"^  case (\d+): .*?\n(.*?)^    break;", resolver, re.M | re.S):
    for processor, choices in re.findall(r"^    if \(SchedModel->getProcessorID\(\) == (\d+)\) \{.*?\n(.*?)^    \}", body, re.M | re.S):
        result = []
        for condition, target in re.findall(r"(?:if \((.*?)\)\s*\n\s*)?return (\d+);", choices, re.S):
            condition = re.sub(r"\s+", " ", condition).strip()
            result.append((conditions.setdefault(condition, len(conditions) + 1) if condition else 0, int(target)))
        assert result[-1][0] == 0 and all(condition for condition, _ in result[:-1])
        variants[int(processor), int(sched_class)] = joined(result)

for name, body in re.findall(r"^static const llvm::MCSchedModel (\w+) = \{\n(.*?)^\};", subtarget, re.M | re.S):
    if name == "NoSchedModel":
        continue
    fields = {}
    for value, comment in re.findall(r"^  (\d+|true|false), // (.*)$", body, re.M):
        fields[comment.replace(" ", "")] = int(value) if value.isdigit() else int(value == "true")
    for field in re.findall(r"^  MCSchedModel::Default(\w+),$", body, re.M):
        fields[field] = DEFAULTS[field]
    processor = fields["ProcessorID"]
    data.append(" ".join(["M", name, *(str(fields[field]) for field in ("ProcessorID", "IssueWidth", "MicroOpBufferSize", "LoopMicroOpBufferSize", "LoadLatency",
                                                                         "HighLatency", "MispredictPenalty", "PostRAScheduler"))]))
    # The scheduler does not know intervals.
    assert not fields["EnableIntervals"]
    if f"static const llvm::MCProcResourceDesc {name}ProcResources[]" not in subtarget:
        continue
    units = [int(item) for item in re.findall(r"^\s*(.*?)(?://.*)?$", initializer(subtarget, f"{name}ProcResourceSubUnits[] = {{"), re.M)
             for item in re.findall(r"\d+", item)]
    for resource, count, parent, size, sub_units in re.findall(r'^  \{"(\w+)",\s*(\d+), (\d+), (-?\d+), (.*?)\}', initializer(subtarget, f"{name}ProcResources[] = {{"), re.M)[1:]:
        start = int(sub_units.split("+")[1]) if "+" in sub_units else 0
        data.append(f"R {resource} {count} {parent} {size} " + (",".join(map(str, units[start:start + int(count)])) if start else "-"))
    descriptions, classes = {}, []
    for number, (uops, begins, ends, _, write, write_count, latency, latency_count, advance, advance_count) in enumerate(rows(subtarget, f"{name}SchedClasses[] = {{")):
        if uops == INVALID:
            classes.append(0)
            continue
        if uops == VARIANT:
            line = "V " + variants[processor, number]
        else:
            line = f"D {uops} {begins + 2 * ends} " + " ".join(
                joined(table[first:first + count]) for table, first, count in ((writes, write, write_count), (latencies, latency, latency_count), (advances, advance, advance_count)))
        classes.append(descriptions.setdefault(line, len(descriptions) + 1))
    assert len(descriptions) < 4096
    data += [*descriptions, "C " + "".join(f"{number:03x}" for number in classes)]
(ROOT / "lib/data/x86-schedule.txt").write_text("\n".join(data) + "\n")


def beef(condition):
    while condition.startswith("("):
        condition = condition[1:-1].strip()
    condition = re.sub(r"llvm::is_contained\(\{(.*?)\}, MI->getOpcode\(\)\)", r"Is(inst, \1)", condition)
    condition = condition.replace("X86InstrInfo::hasLockPrefix(*MI)", "X86InstrInfo.HasLockPrefix(inst)")
    condition = condition.replace("X86InstrInfo::isThreeOperandsLEA(*MI)", "X86InstrInfo.IsThreeOperandsLEA(inst)")
    condition = re.sub(r"MI->getOperand\((\d+)\)\.(getReg\(\)|getImm\(\)|isImm\(\))",
                       lambda match: f"inst.mOperands[{match[1]}].{ {'getReg()': 'Reg', 'getImm()': 'Imm', 'isImm()': 'IsImm'}[match[2]]}", condition)
    condition = condition.replace("MI->getOpcode()", "inst.Opcode")
    condition = re.sub(r"X86::COND_(\w+)", r"X86.COND_\1", condition)
    # Registers are compared as numbers.
    condition = re.sub(r"\.Reg != X86::", r".Reg.mID != X86.", condition)
    condition = condition.replace("X86::", "X86.")
    condition = re.sub(r"\s+", " ", condition).replace("( ", "(").replace(" )", ")")
    assert "::" not in condition and "->" not in condition, condition
    return condition


lines = license.lines() + ["// Generated by scripts/gen/x86_schedule.py from llvm/lib/Target/X86/X86.td", "using System;", "using BeefLLVM.CodeGen;", "", "namespace BeefLLVM.Target;", "",
                           "/// What scheduling classes in lib/data/x86-schedule.txt depend on.", "static class X86SchedPredicates", "{",
                           "\tstatic bool Is(MachineInstr inst, params int[] opcodes)", "\t{", "\t\tfor (let opcode in opcodes)", "\t\t{",
                           "\t\t\tif (inst.Opcode == opcode)", "\t\t\t\treturn true;", "\t\t}", "\t\treturn false;", "\t}", "",
                           "\t/// Whether the condition with that number holds. 0 always does.", "\tpublic static bool Holds(int condition, MachineInstr inst)", "\t{", "\t\tswitch (condition)", "\t\t{"]
for condition, number in conditions.items():
    lines.append(f"\t\tcase {number}: return {beef(condition)};")
lines += ["\t\tcase 0: return true;", '\t\tdefault: Runtime.FatalError("Unknown condition");', "\t\t}", "\t}", "}"]
(ROOT / "lib/src/Target/X86/X86SchedPredicates.bf").write_text("\n".join(lines) + "\n")
