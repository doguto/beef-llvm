#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Generates lib/data/intrinsics.txt from llvm/include/llvm/IR/Intrinsics*.td, using llvm-tblgen from the toolchain.

One record per line:
  F <memory effects or -> <kind>...       function attribute set
  A <kind[:value]>...                     argument attribute set
  L <argument number>:<A record>...       attributes of all arguments; number 0 is the return value
  I <name> <type signature in hex> <F record or -> <L record> <1 if overloaded>
"""
import pathlib
import re
import subprocess
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
INCLUDE = ROOT / ".toolchain/llvm-project/llvm/include"
TBLGEN = ROOT / ".toolchain/llvm/bin/llvm-tblgen"
NO_ATTRIBUTES = 127


def tblgen():
    with tempfile.TemporaryDirectory() as directory:
        path = pathlib.Path(directory) / "out.inc"
        subprocess.run(
            [TBLGEN, "-gen-intrinsic-impl", "llvm/IR/Intrinsics.td", "-I", ".", "-o", path],
            cwd=INCLUDE,
            check=True,
        )
        return path.read_text()


def table(text, name):
    """The initializer of a C++ array, without comments."""
    body = re.search(r"\b%s\[\] = \{(.*?)\n\};" % name, text, re.S).group(1)
    return re.sub(r"/\*.*?\*/|//[^\n]*", "", body)


def numbers(text, name):
    items = (item.strip() for item in table(text, name).split(","))
    return [eval("(%s)" % re.sub(r"\b(\d+)U\b", r"\1", item)) for item in items if item]


def pairs(text, name):
    return re.findall(r"\{(\d+), (\d+)\}", table(text, name))


def attribute_sets(text, function):
    body = text[text.index("static AttributeSet %s(" % function):]
    body = body[: body.index("\n}")]
    for case in re.split(r"\n\s*case \d+:", body)[1:]:
        memory, attributes = "-", []
        for line in re.findall(r"Attribute::get\w*\(C, .*", case):
            if match := re.search(r"createFromIntValue\((\d+)\)", line):
                memory = match.group(1)
            elif "CaptureInfo::none()" in line:
                attributes.append("Captures")
            elif match := re.fullmatch(r"Attribute::get\(C, Attribute::(\w+)\),", line):
                attributes.append(match.group(1))
            elif match := re.fullmatch(r"Attribute::get\(C, Attribute::(\w+), (\d+)\),", line):
                attributes.append("%s:%s" % match.groups())
            elif match := re.match(r"Attribute::get\(C, Attribute::Range, ConstantRange\(APInt\(BitWidth, (-?\d+),.*?APInt\(BitWidth, (-?\d+),", line):
                attributes.append("Range:%s:%s" % match.groups())
            else:
                raise ValueError(line)
        yield memory, attributes


def main():
    text = tblgen()
    storage = text[text.index("IntrinsicNameTableStorage[]"):]
    storage = storage[: storage.index(";\n")]
    names = re.findall(r'"(llvm\.[^"\\]+)\\0"', storage)
    overloaded = numbers(text, "OTable")
    signatures = numbers(text, "IIT_Table")[:-1]  # closed by a 0
    attributes = numbers(text, "IntrinsicsToAttributesMap")
    assert len(names) == len(signatures) == len(attributes)

    # Rows of the long table end where the signatures that share them end.
    long_table = numbers(text, "IIT_LongEncodingTable")
    row_ends = []
    for row in table(text, "IIT_LongEncodingTable").split("\n"):
        count = len([item for item in row.split(",") if item.strip()])
        row_ends += [len(row_ends) + count] * count

    def signature(value):
        if value >> 15:
            offset = value & 0x7FFF
            entry = long_table[offset:row_ends[offset]]
            assert entry[-1] == 0
            return entry[:-1]
        entry = []
        while True:
            entry.append(value & 15)
            value >>= 4
            if value == 0:
                return entry

    out = []
    for memory, kinds in attribute_sets(text, "getIntrinsicFnAttributeSet"):
        out.append(" ".join(["F", memory] + kinds))
    for _, kinds in attribute_sets(text, "getIntrinsicArgAttributeSet"):
        out.append(" ".join(["A"] + kinds))
    arguments = pairs(text, "ArgAttrIdTable")
    for start, count in pairs(text, "ArgAttributesInfoTable"):
        out.append(" ".join(["L"] + ["%s:%s" % pair for pair in arguments[int(start):int(start) + int(count)]]))
    for index, name in enumerate(names):
        number = index + 1
        function, argument = attributes[index] >> 8, attributes[index] & 255
        out.append("I %s %s %s %d %d" % (
            name,
            bytes(signature(signatures[index])).hex(),
            "-" if function == NO_ATTRIBUTES else function,
            argument,
            overloaded[number // 8] >> (number % 8) & 1,
        ))
    path = ROOT / "lib/data/intrinsics.txt"
    path.parent.mkdir(exist_ok=True)
    path.write_text("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
