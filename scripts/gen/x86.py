#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Generates the x86 register and instruction tables from llvm/lib/Target/X86/X86.td, using bltblgen from the build.

lib/src/Target/X86/X86Enums.bf      constants for registers, register classes, sub-register indices and instructions
lib/data/x86-registers.txt          one record per line, all in the order of their numbers:
  I <name> <offset> <size>                                                       sub-register index, from 1
  R <name> <asm name> <encoding> <DWARF number, that in 32-bit code> <index:sub-register,...>   register, from 0
  C <name> <size> <spill size> <spill alignment> <copy cost> <allocatable> <types,...> <registers,...>    register class, from 0
lib/data/x86-operands.txt           shared parts of the instructions, in the order of their numbers:
  M <print method>
  K <name> <print method>                                                        operand kind: the .td record of an operand
  O <kind:class:type:tied to:early clobber> ...                                   operand list
  U <uses,...> <defs,...>                                                        implicit operands
lib/data/x86-instructions.txt       fixed-width lines of hex fields, so that line N describes instruction N:
  TSFlags(14) flags(12) defs(1) size(2) implicit operands(3) operand list(3) offsets into x86-asm.txt(5 5)
lib/data/x86-asm.txt                assembly strings in AT&T and Intel syntax; an operand is '$', a letter for its print method, and '0' + its number; "$$" is a '$'
lib/data/x86-instruction-names.txt  one per line
lib/data/x86-asm-matcher.txt        what the assembly parser accepts in 64-bit mode:
  R <name> <register>                                                            register name
  A <mnemonic> <mnemonic>                                                        mnemonic alias in AT&T syntax
  B <mnemonic> <mnemonic>                                                        mnemonic alias in Intel syntax
  T <text>                                                                       operand class of a token; classes are numbered from 1
  G <registers,...>                                                              operand class of registers
  P <name>                                                                       operand class with a predicate of X86Operand
  V <step> ...                                                                   how parsed operands become those of the instruction, from 0:
      method:operand, reg:register, imm:value or tied:operand of the instruction,parsed operand,parsed operand
  F <text>                                                                       missing feature, from 1
  M <mnemonic> <opcode:V:F:classes,...> ...                                      instructions of a mnemonic, in the order to try them, in AT&T syntax
  N <mnemonic> <opcode:V:F:classes,...> ...                                      the same in Intel syntax
"""
import json
import os
import pathlib
import re
import subprocess
import tempfile

import license

ROOT = pathlib.Path(__file__).resolve().parents[2]
TOOLCHAIN = pathlib.Path(os.environ.get("BEEF_LLVM_TOOLCHAIN", ROOT / ".toolchain"))
X86 = TOOLCHAIN / "llvm-project/llvm/lib/Target/X86"
TBLGEN = pathlib.Path(os.environ.get("BLTBLGEN", ROOT / "build/Release_Linux64/bltblgen/bltblgen"))

# Bits of MCInstrDesc.Flags that upstream does not have. Upstream's own flags end at bit 40.
CODE_GEN_ONLY, ASM_PARSER_ONLY, ONLY_64_BIT, NOT_64_BIT = 44, 45, 46, 47


def tblgen(directory, name, *arguments):
    path = pathlib.Path(directory) / name
    subprocess.run([TBLGEN, "X86.td", "-I", "../../../include", "-I", ".", "-o", path, *arguments], cwd=X86, check=True)


def enum(text, start):
    """Names and values of the C++ enum after the given text."""
    body = text[text.index(start):]
    body = body[body.index("{") + 1:body.index("};")]
    names, value = [], 0
    for name, explicit in re.findall(r"^\s*(\w+)(?:\s*=\s*(\d+))?,", body, re.M):
        value = int(explicit) if explicit else value
        names.append((name, value))
        value += 1
    return names


def block(text, start):
    """The initializer of a C++ array."""
    body = text[text.index(start):]
    return body[body.index("{") + 1:body.index("\n};")]


def flatten_variants(text, variant=0):
    """Port of FlattenAsmStringVariants: keeps one of the alternatives in every {a|b}."""
    out = ""
    while text:
        match = re.search(r"\{", text)
        while match and match.start() > 0 and text[match.start() - 1] in "$\\":
            match = re.compile(r"\{").search(text, match.end())
        if not match:
            return out + text
        out += text[:match.start()]
        text = text[match.start() + 1:]
        depth, alternatives, begin, position = 0, [], 0, 0
        while True:
            c = text[position]
            escaped = position > 0 and text[position - 1] == "\\"
            if c == "{" and not escaped:
                depth += 1
            elif c == "|" and depth == 0:
                alternatives.append(text[begin:position])
                begin = position + 1
            elif c == "}" and not escaped:
                if depth == 0:
                    alternatives.append(text[begin:position])
                    break
                depth -= 1
            position += 1
        if variant < len(alternatives):
            # Braces of ${name} inside an alternative stay; literal ones are not alternatives either.
            out += alternatives[variant]
        text = text[position + 1:]
    return out


class Interner:
    def __init__(self):
        self.items = {}

    def add(self, item):
        return self.items.setdefault(item, len(self.items))


def registers(text_enums, text_mc, text_target, defs):
    names = [name for name, _ in enum(text_enums, "enum : unsigned") if name != "NUM_TARGET_REGS"]
    numbers = {name: index for index, name in enumerate(names)}
    encodings = [int(item) for item in block(text_mc, "X86RegEncodingTable[]").split(",") if item.strip()]
    dwarf, dwarf32 = (dict(re.findall(r"\{ X86::(\w+), (-?\d+)U \}", block(text_mc, "X86EHFlavour%dL2Dwarf[]" % flavour))) for flavour in (0, 2))
    indices = re.findall(r'"(\w+)"', re.search(r"SubRegIndexNameTable\[\] = \{(.*?)\}", text_target).group(1))
    out = []
    for name in indices:
        record = defs[name]
        assert not record["ComposedOf"]
        out.append("I %s %d %d" % (name, record["Offset"], record["Size"]))

    def sub_registers(name):
        """Transitive, since every index names the same part of all registers that contain it."""
        record = defs[name]
        found = {}
        for index, register in zip(record["SubRegIndices"], record["SubRegs"]):
            found[index["def"]] = register["def"]
            for inner, value in sub_registers(register["def"]).items():
                found.setdefault(inner, value)
        return found

    def register_record(name):
        if name in defs:
            return defs[name], sub_registers(name)
        # K0_K1 and the like come from a RegisterTuples record.
        parts = name.split("_")
        assert len(parts) == 2 and parts[0][0] == "K", name
        return {"AsmName": ""}, {"sub_mask_0": parts[0], "sub_mask_1": parts[1]}

    assert len(encodings) == len(names)
    for number, name in enumerate(names):
        if number == 0:
            out.append("R NoRegister - 0 -1,-1 -")
            continue
        record, subs = register_record(name)
        out.append("R %s %s %d %s %s" % (
            name,
            record["AsmName"].replace(" ", "_") or "-",
            encodings[number],
            dwarf.get(name, "-1") + "," + dwarf32.get(name, "-1"),
            ",".join("%d:%d" % (indices.index(i) + 1, numbers[r]) for i, r in sorted(subs.items(), key=lambda s: indices.index(s[0]))) or "-",
        ))

    members = {
        name: [numbers[r] for r in re.findall(r"X86::(\w+)", body)]
        for name, body in re.findall(r"const MCPhysReg (\w+)\[\] = \{(.*?)\};", text_mc, re.S)
    }
    # A list may begin in the middle of another one. Each ends with Other.
    type_table = re.findall(r"MVT::(\w+)", block(text_target, "VTLists[] ="))
    infos = block(text_target, "RegClassInfos[] =").split("// Mode = ")
    mode = next(info for info in infos if "(X86_64)" in info)
    sizes = {name: values for *values, name in re.findall(r"\{ (\d+), (\d+), (\d+), /\*VTLists\+\*/(\d+) \},\s*// (\w+)", mode)}
    classes = []
    for name, copy_cost, allocatable in re.findall(
        r"\{ (\w+), \w+Bits, \d+, \d+, sizeof\(\w+\), X86::\w+RegClassID, \d+, (-?\d+), (true|false), ", block(text_mc, "X86MCRegisterClasses[]")
    ):
        size, spill_size, spill_alignment, type_offset = sizes[name]
        start = int(type_offset)
        type_list = type_table[start:type_table.index("Other", start)]
        classes.append(name)
        out.append("C %s %s %s %s %s %d %s %s" % (
            name, size, spill_size, spill_alignment, copy_cost, allocatable == "true",
            ",".join(type_list) or "-", ",".join(map(str, members[name])),
        ))
    return names, numbers, indices, classes, out


def matcher(text, register_numbers, opcode_numbers):
    """Port of the tables and of MatchInstructionImpl's helpers in the -gen-asm-matcher output."""
    out = []
    section = text[text.index("static MCRegister MatchRegisterName("):text.index("#endif // GET_REGISTER_MATCHER")]
    register_names = re.findall(r'return X86::(\w+);\s*// "(.*)"', section)
    assert len(register_names) > 200
    out += ["R %s %d" % (name.replace(" ", "_"), register_numbers[register]) for register, name in register_names]

    # Every mode of the processor has a bit in masks.
    modes = {
        1: {"In64BitMode", "Not16BitMode", "NotX32Mode"},
        2: {"In32BitMode", "Not64BitMode", "Not16BitMode", "NotX32Mode"},
        4: {"In16BitMode", "Not64BitMode", "NotX32Mode"},
    }
    masks = {feature: sum(bit for bit, features in modes.items() if feature in features) for feature in set().union(*modes.values())}
    body = text[text.index("static void applyMnemonicAliases("):text.index("enum {\n  Tie0_1_1")]
    # The end of the switch over the variants.
    end = body.index("\n  }\n", body.index("\n  case 1:\n"))
    targets = {}
    variants = body[body.index("  case 0:\n"):body.index("\n  case 1:\n")], body[body.index("\n  case 1:\n"):end]
    for letter, variant, bit in ((letter, variant, bit) for letter, variant in zip("AB", variants) for bit in modes):
        aliases = {}
        for part in (variant, body[end:]):
            # An unconditional alias has its name in a comment after it, a conditional one after the first condition.
            name, wanted, taken = None, None, False
            for condition, name_1, target, name_2 in re.findall(
                r'if \(Features\.test\(Feature_(\w+)Bit\)\)(?:\s*// "(.*)")?|Mnemonic = "(.*)";(?:\s*// "(.*)")?', part
            ):
                if condition:
                    if name_1:
                        name, taken = name_1, False
                    wanted = condition in modes[bit] and not taken
                elif name_2:
                    aliases.setdefault(name_2, target)
                    wanted = None
                elif wanted:
                    aliases.setdefault(name, target)
                    taken = True
        targets[letter] = targets.get(letter, {})
        for item in aliases.items():
            targets[letter][item] = targets[letter].get(item, 0) | bit
    out += ["%s %d %s %s" % (letter, mask, *item) for letter, items in targets.items() for item, mask in items.items()]

    kinds = [(name, comment) for name, comment in re.findall(r"^  (MCK_\w+), // (.*)$", text, re.M)]
    numbers = {name: index for index, (name, _) in enumerate(kinds, 1)}
    order = {"InvalidMatchClass": 0, "OptionalMatchClass": 1} | {name: index + 1 for name, index in numbers.items()}
    subclasses = text[text.index("static bool isSubclass("):text.index("static unsigned validateOperandClass(")]
    offsets = [tuple(map(int, item)) for item in re.findall(r"\{(\d+), (\d+), (\d+)\}", subclasses)]
    bits = [int(item, 16) for item in re.findall(r"0x([0-9A-F]{2}),", subclasses[subclasses.index("Data[] ="):])]
    assert len(offsets) == len(kinds) + 2

    def is_subclass(a, b):
        offset, start, length = offsets[a]
        index = b - start
        return a == b or (0 <= index < length and bits[(index + offset) // 8] >> (index + offset) % 8 & 1)

    validate = text[text.index("static unsigned validateOperandClass("):]
    by_register = re.findall(r"(\w+),", block(validate, "static constexpr uint16_t Table[X86::NUM_TARGET_REGS]").split("    };")[0])
    assert len(by_register) == len(register_numbers)
    by_mode = block(validate, "RegClassByHwModeMatchTable[3][5]")
    by_mode = [
        {b: a for a, b in re.findall(r"(MCK_\w+), // (\w+)", by_mode[by_mode.index("{ // " + mode):].split("}")[0])} for mode in ("X86_64", "DefaultMode")
    ]
    assert len(by_mode[0]) == len(by_mode[1]) == 5
    for name, comment in kinds:
        if name.startswith("MCK__"):
            out.append("T %s" % comment.strip("'"))
        elif "register class" in comment:
            # Those that depend on the mode have the registers for 64 bits and then those for the other modes.
            names = [table[name.removeprefix("MCK_RegByHwMode_")] for table in by_mode] if "hwmode" in comment else [name]
            members = [[str(number) for number, kind in enumerate(by_register) if is_subclass(order[kind], order[wanted])] for wanted in names]
            out.append("G %s" % ";".join(map(",".join, members)))
        else:
            out.append("P %s" % name.removeprefix("MCK_"))

    ties = {name: values for name, values in re.findall(r"/\* (Tie\w+) \*/ \{ (\d+, \d+, \d+) \}", text)}
    conversions = {}
    table = text[text.index("static const uint8_t ConversionTable["):text.index("static const char MnemonicTable[]")]
    for name, body in re.findall(r"^  // (Convert_\w+)\n  \{ (.*?)CVT_Done \}", table, re.M):
        steps = []
        for method, operand in re.findall(r"CVT_(\w+), (\w+),", body):
            if value := re.fullmatch(r"imm_95_(\d+)", method):
                steps.append("imm:" + value[1])
            elif value := re.fullmatch(r"reg([A-Z]\w+)", method):
                steps.append("reg:%d" % register_numbers[value[1]])
            elif method == "Tied":
                steps.append("tied:" + ties[operand].replace(" ", ""))
            else:
                steps.append("%s:%s" % (method.removeprefix("95_"), operand))
        conversions[name] = len(conversions)
        out.append(" ".join(["V"] + steps))

    feature_names = dict(re.findall(r'case Feature_(\w+)Bit: return "(.*)";', text))
    missing = {}
    instructions = []
    for letter, table in zip("MN", ("MatchTable0", "MatchTable1")):
        mnemonics = {}
        entries = block(text, "static const MatchEntry %s[]" % table)
        for mnemonic, opcode, conversion, feature, classes in re.findall(
            r"/\* (.*?) \*/, X86::(\w+), (\w+), AMFBS_(\w+), \{ (.*?) \}, \},", entries
        ):
            number = 0
            if feature != "None":
                number = missing.setdefault(feature_names[feature], len(missing) + 1)
            mnemonics.setdefault(mnemonic, []).append("%d:%d:%d:%s" % (
                opcode_numbers[opcode], conversions[conversion], number, ",".join(str(numbers[name]) for name in classes.split(", ") if name.strip())))
        assert sum(map(len, mnemonics.values())) == entries.count("AMFBS_")
        instructions += ["%s %s %s" % (letter, mnemonic, " ".join(items)) for mnemonic, items in mnemonics.items()]
    names = {name: feature for feature, name in feature_names.items()}
    out += ["F %d %s" % (masks[names[name]], name) for name in missing]
    out += instructions
    return out


def main():
    with tempfile.TemporaryDirectory() as directory:
        tblgen(directory, "x86.json", "-dump-json")
        tblgen(directory, "instr.inc", "-gen-instr-info")
        tblgen(directory, "reg.inc", "-gen-register-info")
        tblgen(directory, "matcher.inc", "-gen-asm-matcher")
        directory = pathlib.Path(directory)
        defs = json.loads((directory / "x86.json").read_text())
        instr = (directory / "instr.inc").read_text()
        asm_matcher = (directory / "matcher.inc").read_text()
        reg_enums, reg_mc, reg_target = ((directory / ("reg%s.inc" % part)).read_text() for part in ("Enums", "MCDesc", "TargetDesc"))
    header = (TOOLCHAIN / "llvm-project/llvm/include/llvm/MC/MCInstrDesc.h").read_text()
    data = ROOT / "lib/data"

    register_names, register_numbers, indices, classes, register_lines = registers(reg_enums, reg_mc, reg_target, defs)
    (data / "x86-registers.txt").write_text("\n".join(register_lines) + "\n")

    opcodes = [(name, value) for name, value in enum(instr, "enum {") if name != "INSTRUCTION_LIST_END"]
    assert [value for _, value in opcodes] == list(range(len(opcodes)))
    (data / "x86-asm-matcher.txt").write_text("\n".join(matcher(asm_matcher, register_numbers, dict(opcodes))) + "\n")
    # Not enum(): some entries carry documentation.
    flag_body = header[header.index("enum Flag {"):]
    flag_names = re.findall(r"^  (\w+)(?: = 0)?,", flag_body[:flag_body.index("};")], re.M)
    assert flag_names[-1] == "Authenticated" and len(flag_names) == 41
    flag_bits = {name: index for index, name in enumerate(flag_names)}
    operand_types = {name: int(value) for name, value in re.findall(r"^  (OPERAND_\w+) = (\d+),", header, re.M)}
    operand_types["OPERAND_ROUNDING_CONTROL"] = operand_types["OPERAND_FIRST_TARGET"]
    operand_types["OPERAND_COND_CODE"] = operand_types["OPERAND_FIRST_TARGET"] + 1
    # Operands with pointers have other registers in 32-bit code. X86InstrInfo.GetRegClass knows these numbers.
    pointer_classes = {name: -2 - index for index, name in enumerate(
        ("x86_ptr_rc", "ptr_rc_nosp", "ptr_rc_norex", "ptr_rc_norex_nosp", "ptr_rc_tailcall"))}

    table = instr[instr.index("extern const X86InstrTable X86Descs = {"):instr.index("extern const char X86InstrNameData[]")]
    implicit, operand_infos = [], []
    for line in table.split("\n"):
        if re.match(r"\s+/\* \d+ \*/ X86::", line):
            offset, body = re.match(r"\s+/\* (\d+) \*/ (.*)", line).groups()
            assert int(offset) == len(implicit)
            implicit += [register_numbers[name] for name in re.findall(r"X86::(\w+)", body)]
        elif re.match(r"\s+/\* \d+ \*/ \{", line):
            offset, body = re.match(r"\s+/\* (\d+) \*/ (.*)", line).groups()
            assert int(offset) == len(operand_infos), line
            for register_class, flags, kind, constraint in re.findall(r"\{ ([^,]+), ([^,]+), ([^,]+), ([^}]+) \}", body):
                name = register_class.replace("X86::", "").replace("RegClassID", "")
                class_number = -1 if name == "-1" else pointer_classes[name] if name in pointer_classes else classes.index(name)
                kind = kind.split("::")[1]
                tied = re.search(r"TIED_TO\((\d+)\)", constraint)
                operand_infos.append((class_number, operand_types[kind], int(tied.group(1)) if tied else -1, int("EARLY_CLOBBER" in constraint)))

    descs = {}
    for match in re.finditer(
        r"^    \{ (\d+),\t(\d+),\t(\d+),\t(\d+),\t\d+,\t(\d+),\t(\d+),\tX86OpInfoBase \+ (\d+),\t(\d+),\t([^,]*), 0x([0-9a-f]+)ULL \},  // (\w+)$", table, re.M
    ):
        *numbers, flags, ts_flags, name = match.groups()
        opcode, operand_count, def_count, size, use_count, implicit_def_count, info, implicit_offset = map(int, numbers)
        # The comment names the record. Records of a few generic instructions are anonymous.
        assert name == opcodes[opcode][0] or name.startswith("anonymous_")
        name = opcodes[opcode][0]
        descs[name] = (
            operand_infos[info:info + operand_count], def_count, size,
            implicit[implicit_offset:implicit_offset + use_count],
            implicit[implicit_offset + use_count:implicit_offset + use_count + implicit_def_count],
            sum(1 << flag_bits[flag] for flag in re.findall(r"MCID::(\w+)", flags)), int(ts_flags, 16),
        )
        assert len(descs[name][0]) == operand_count
    assert len(descs) == len(opcodes)

    kinds, methods, operand_lists, implicit_lists, asm_strings = Interner(), Interner(), Interner(), Interner(), {}
    asm_size = 0
    instructions = []
    for name, _ in opcodes:
        record = defs[name]
        infos, def_count, size, uses, implicit_defs, flags, ts_flags = descs[name]
        for field, bit in (("isCodeGenOnly", CODE_GEN_ONLY), ("isAsmParserOnly", ASM_PARSER_ONLY)):
            flags |= (record[field] or 0) << bit
        predicates = {predicate["def"] for predicate in record["Predicates"]}
        flags |= ("In64BitMode" in predicates) << ONLY_64_BIT
        flags |= bool(predicates & {"Not64BitMode", "In32BitMode"}) << NOT_64_BIT

        operand_list, printers = [], {}
        for dag in (record["OutOperandList"], record["InOperandList"]):
            for value, operand_name in dag["args"]:
                kind = value["def"]
                if kind == "variable_ops":
                    continue
                operand = defs[kind]
                method = operand.get("PrintMethod", "printOperand")
                sub_operands = operand.get("MIOperandInfo")
                count = max(len(sub_operands["args"]) if sub_operands else 1, 1)
                printers[operand_name] = len(operand_list), method
                operand_list += [kinds.add((kind, methods.add(method)))] * count
        assert len(operand_list) == len(infos), name

        def operand_code(match):
            operand_name = match.group(1) or match.group(2)
            if not operand_name:
                return "$$"
            number, method = printers[operand_name]
            assert number < 64
            return "$%c%c" % (ord("a") + methods.add(method), ord("0") + number)

        offsets = []
        for variant in (0, 1):
            asm = flatten_variants(record["AsmString"], variant)
            assert "\\$" not in asm and ":" not in "".join(re.findall(r"\$\{[^}]*\}", asm)), asm
            asm = re.sub(r"\$\$|\$(\w+)|\$\{(\w+)\}", operand_code, asm)
            asm = re.sub(r"\\([{}|])", r"\1", asm).replace("\n", "\x01")
            assert "\\" not in asm, asm
            if asm not in asm_strings:
                asm_strings[asm] = asm_size
                asm_size += len(asm) + 1
            offsets.append(asm_strings[asm])
        instructions.append("%014x%012x%x%02x%03x%03x%05x%05x" % (
            ts_flags, flags, def_count, size, implicit_lists.add((tuple(uses), tuple(implicit_defs))),
            operand_lists.add(tuple((kind, *info) for kind, info in zip(operand_list, infos))), *offsets,
        ))
    assert len(set(map(len, instructions))) == 1
    (data / "x86-instructions.txt").write_text("\n".join(instructions) + "\n")
    (data / "x86-instruction-names.txt").write_text("\n".join(name for name, _ in opcodes) + "\n")
    (data / "x86-asm.txt").write_text("\n".join(asm_strings) + "\n")

    def joined(values):
        return ",".join(map(str, values)) or "-"

    lines = ["M %s" % name for name in methods.items]
    lines += ["K %s %d" % kind for kind in kinds.items]
    lines += [" ".join(["O"] + [":".join(map(str, operand)) for operand in operands]) for operands in operand_lists.items]
    lines += ["U %s %s" % (joined(uses), joined(defs_)) for uses, defs_ in implicit_lists.items]
    (data / "x86-operands.txt").write_text("\n".join(lines) + "\n")

    out = license.lines() + ["// Generated by scripts/gen/x86.py from llvm/lib/Target/X86/X86.td", "namespace BeefLLVM.Target;", ""]

    def constants(owner, names, first=0):
        out.append("%s\n{" % owner)
        out.extend("\tpublic const uint16 %s = %d;" % (name, number) for number, name in enumerate(names, first))
        out.append("}\n")

    constants("extension X86", register_names)
    constants("extension X86", indices, 1)
    constants("extension X86", [name for name, _ in opcodes])
    constants("/// Numbers of register classes.\nstatic class X86RegClass", classes)

    # A sequence of ENTRY and ENTRYS lines, where ENTRYS is a macro that is redefined in between.
    text = (X86 / "MCTargetDesc/X86EncodingOptimizationForImmediate.def").read_text().replace("\\\n", " ")
    forms, suffixes = [], []
    for line in text.splitlines():
        if line.startswith("#define ENTRYS("):
            suffixes = [match or "" for match in re.findall(r"ENTRY\(LONG(?:##(\w+))?,", line)]
        elif match := re.fullmatch(r"(ENTRYS?)\((\w+), (\w+)\)", line):
            for suffix in suffixes if match[1] == "ENTRYS" else [""]:
                forms.append((match[3] + suffix, match[2] + suffix))
    assert len(forms) > 200, forms
    out.append("extension X86\n{\n\t/// Instructions with an 8-bit immediate and those that differ only in having a longer one.")
    out.append("\tpublic const (uint16 shortForm, uint16 longForm)[%d] cLongImmediateForms = .(" % len(forms))
    out.append(",\n".join("\t\t(%s, %s)" % form for form in forms) + ");\n}\n")

    path = ROOT / "lib/src/Target/X86/X86Enums.bf"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(out).rstrip("\n") + "\n")


if __name__ == "__main__":
    main()
