#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Generates lib/data/x86-target-registers.txt from llvm/lib/Target/X86/X86.td, using bltblgen from the build.

It holds what the code generator needs to know about registers beyond lib/data/x86-registers.txt. One record per line, lists are
separated by commas and '-' stands for an empty one; registers, classes, indices and units are given by number:
  X <lane mask> <rotation> <row of composed indices>            sub-register index, from 1; the masks are hexadecimal
  R <sub-registers> <their indices> <super-registers> <units> <lane masks of the units> <artificial> <cost per use> <allocatable>
                                                                register, from 0
  U <roots>                                                     register unit, from 0
  U* <pressure sets>                                            the pressure sets of all units, separated by spaces
  C <sub-classes> <index:classes whose parts are in this one;...> <lane mask> <priority> <global priority> <disjunct> <covered>
    <super-classes> <alternative order> <when to use it> <sub-class by index> <class of parts by index> <weight> <weight limit> <pressure sets>
                                                                register class, from 0
  P <name> <limit>                                              register pressure set, from 0
  M <name> <registers>                                          mask of preserved registers
  S <name> <registers>                                          list of callee-saved registers, in the order to save them
"""
import pathlib
import re
import tempfile

import x86

DATA = x86.ROOT / "lib/data/x86-target-registers.txt"


def section(text, start, end="\n}"):
    body = text[text.index(start):]
    return body[:body.index(end)]


def joined(values):
    return ",".join(map(str, values)) or "-"


def integers(text):
    return [int(item, 0) for item in re.findall(r"-?\b(?:0x[0-9A-Fa-f]+|\d+)\b", re.sub(r"/\*.*?\*/|//.*", "", text))]


def main():
    with tempfile.TemporaryDirectory() as directory:
        x86.tblgen(directory, "reg.inc", "-gen-register-info")
        enums, desc, target = ((pathlib.Path(directory) / ("reg%s.inc" % part)).read_text() for part in ("Enums", "MCDesc", "TargetDesc"))
    names = [name for name, _ in x86.enum(enums, "enum : unsigned") if name != "NUM_TARGET_REGS"]
    register = {name: index for index, name in enumerate(names)}
    classes = [name for name, _ in x86.enum(enums, "// Register classes")]
    class_id = {name.removesuffix("RegClassID"): index for index, name in enumerate(classes)}
    indices = re.findall(r'"(\w+)"', re.search(r"SubRegIndexNameTable\[\] = \{(.*?)\}", target).group(1))
    index_id = {name: number for number, name in enumerate(indices, 1)}

    def registers_in(text):
        return [register[name] for name in re.findall(r"X86::(\w+)", text)]

    out = []
    # Sub-register indices.
    masks = [int(item, 16) for item in re.findall(r"LaneBitmask\(0x(\w+)\)", section(target, "SubRegIndexLaneMaskTable[]", "};"))]
    rows = section(target, "unsigned X86GenRegisterInfo::composeSubRegIndicesImpl(")
    # A single row serves all indices.
    assert "Rows[1]" in rows
    row = [0 if item == "0" else index_id[item] for item in re.findall(r"(?:X86::)?(\w+), ", rows[rows.index("{ X86::"):rows.index("}", rows.index("{ X86::"))] + " ")]
    assert len(row) == len(indices), row
    sequences = re.findall(r"LaneBitmask\(0x(\w+)\),\s+(\d+) \}, \{ LaneBitmask::getNone\(\), 0 \}", target)
    assert all(mask == "F" * 16 for mask, _ in sequences)
    composite = integers(section(target, "CompositeSequences[] =", "};").split("=", 1)[1])
    for number in range(len(indices)):
        out.append("X %x %s %s" % (masks[number], sequences[composite[number] // 2][1], joined(row)))

    # Registers.
    diffs = integers(section(desc, "X86RegDiffLists[] =", "};").split("=", 1)[1])
    lanes = [int(item, 16) for item in re.findall(r"LaneBitmask\(0x(\w+)\)", section(desc, "X86LaneMaskLists[] =", "};"))]
    index_lists = integers(section(desc, "X86SubRegIdxLists[] =", "};").split("=", 1)[1])
    descs = [list(map(int, item)) for item in re.findall(r"\{ (%s) \}" % ", ".join([r"\d+"] * 8), section(desc, "X86RegDesc[] =", "};"))
             for item in [item.split(", ")]]
    assert len(descs) == len(names)
    costs = integers(section(target, "CostPerUseTable[] =", "};").split("=", 1)[1])
    allocatable = re.findall(r"true|false", section(target, "InAllocatableClassTable[] =", "};"))

    def decode(start, offset):
        result, value = [], start
        while diffs[offset]:
            value = (value + diffs[offset]) & 0xFFFF
            result.append(value)
            offset += 1
        return result

    for number, (_, subs, supers, sub_indices, units, unit_lanes, _, artificial) in enumerate(descs):
        # Number 0 stands for no register.
        sub_list = decode(number, subs) if number else []
        # The first unit is in the low bits, the differences of the others follow.
        unit_list = [units & 0xFFF] + decode(units & 0xFFF, units >> 12) if number else []
        out.append("R %s %s %s %s %s %d %d %d" % (
            joined(sub_list), joined(index_lists[sub_indices:sub_indices + len(sub_list)]), joined(decode(number, supers) if number else []), joined(unit_list),
            joined("%x" % lanes[unit_lanes + i] for i in range(len(unit_list))), artificial, costs[number], allocatable[number] == "true"))

    # Units.
    roots = [registers_in(item) for item in re.findall(r"^  \{ (.*?) \},$", section(desc, "X86RegUnitRoots[][2] =", "};"), re.M)]
    out += ["U " + joined(item) for item in roots]
    sets = [item for item in re.findall(r"-?\d+", re.sub(r"/\*.*?\*/", "", section(target, "RCSetsTable[] =", "};").split("=", 1)[1]))]

    def pressure_sets(offset):
        result = []
        while sets[offset] != "-1":
            result.append(sets[offset])
            offset += 1
        return joined(result)

    unit_starts = integers(section(target, "RUSetStartTable[] =", "};").split("=", 1)[1])
    assert len(unit_starts) == len(roots)
    out.append("U* " + " ".join(map(pressure_sets, unit_starts)))

    # Classes.
    index_sequences = {}
    for offset, body in re.findall(r"/\* (\d+) \*/ (.*)", section(target, "SuperRegIdxSeqs[] =", "};")):
        index_sequences[int(offset)] = integers(body)
    sequence_values = [value for offset in sorted(index_sequences) for value in index_sequences[offset]]

    def class_table(function):
        body = section(target, function)
        tables = re.findall(r"^    \{\t// (\w+)\n(.*?)^    \},$", body, re.M | re.S)
        assert [name for name, _ in tables] == [name.removesuffix("RegClassID") for name in classes]
        return [integers(re.sub(r"//.*", "", table)) for _, table in tables]

    # The entries are numbers of classes plus one, or 0.
    with_sub_reg = class_table("X86GenRegisterInfo::getSubClassWithSubReg(")
    of_sub_reg = class_table("X86GenRegisterInfo::getSubRegisterClass(")
    weights = [tuple(map(int, item)) for item in re.findall(r"\{(\d+), (\d+)\},", section(target, "RCWeightTable[] =", "};"))]
    class_starts = integers(section(target, "RCSetStartTable[] =", "};").split("=", 1)[1])
    words = (len(classes) + 31) // 32
    for number, class_name in enumerate(classes):
        name = class_name.removesuffix("RegClassID")
        record = section(target, "extern const TargetRegisterClass %sRegClass = {" % name, "\n  };")
        fields = [re.sub(r"/\*.*?\*/", "", line).strip().rstrip(",") for line in record.splitlines()[1:]]
        _, _, sequence, lane, priority, global_priority, _, disjunct, covered, supers, order = fields
        mask = integers(section(target, "uint32_t %sSubClassMask[] =" % name, "};").split("=", 1)[1])
        groups = [[32 * w + bit for w in range(words) for bit in range(32) if mask[start + w] >> bit & 1] for start in range(0, len(mask), words)]
        sequence_start = int(sequence.split("+")[1])
        super_indices = []
        while sequence_values[sequence_start]:
            super_indices.append(sequence_values[sequence_start])
            sequence_start += 1
        assert len(groups) == len(super_indices) + 1
        super_classes = []
        if not supers.startswith("nullptr"):
            super_classes = [class_id[item.removesuffix("RegClassID")] for item in re.findall(r"X86::(\w+)", section(target, "unsigned const %sSuperclasses[] =" % name, "};"))]
        alternative, when = [], "-"
        if order != "nullptr":
            alternative = registers_in(re.search(r"AltOrder1\[\] = \{(.*?)\}", section(target, "> %sGetRawAllocationOrder(" % name)).group(1))
            when = {"return MF.getSubtarget<X86Subtarget>().is64Bit();": "64bit", "return Rev;": "reversed"}[
                section(target, "unsigned %sAltOrderSelect(" % name).splitlines()[1].strip()]
        out.append("C %s %s %x %s %d %d %d %s %s %s %s %s %d %d %s" % (
            joined(groups[0]),
            ";".join("%d:%s" % (index, joined(group)) for index, group in zip(super_indices, groups[1:])) or "-",
            int(re.search(r"0x(\w+)", lane).group(1), 16), priority, global_priority == "true", disjunct == "true", covered == "true",
            joined(super_classes), joined(alternative), when, joined(with_sub_reg[number]), joined(of_sub_reg[number]), *weights[number],
            pressure_sets(class_starts[number])))

    set_names = re.findall(r'"(\w+)"', section(target, "PressureNameTable[] =", "};"))
    limits = integers(section(target, "PressureLimitTable[] =", "};").split("=", 1)[1])
    out += ["P %s %d" % item for item in zip(set_names, limits)]

    masks = re.findall(r"static const uint32_t (\w+)_RegMask\[\] = \{(.*?)\};", target, re.S)
    lists = re.findall(r"static const MCPhysReg (\w+)_SaveList\[\] = \{(.*?)\};", target, re.S)
    assert len(masks) > 40 and len(lists) == len(masks)
    for name, body in masks:
        values = integers(body)
        out.append("M %s %s" % (name, joined(32 * w + bit for w, value in enumerate(values) for bit in range(32) if value >> bit & 1)))
    out += ["S %s %s" % (name, joined(registers_in(body))) for name, body in lists]
    DATA.write_text("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
