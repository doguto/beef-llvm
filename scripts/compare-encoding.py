#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Compares the output of "blfuzz x86inst" with upstream's llvm-mc.

usage: compare-encoding.py <directory of llvm-mc> <blfuzz output> <exceptions> <unused>

Every case must pass two checks:
- upstream's disassembler turns the bytes back into the text, unless a fixup hides an operand;
- upstream's assembler turns the text into the same bytes, or if it prefers another encoding of the instruction, into bytes that disassemble to
  the same text and have the same fixups.
Some instructions cannot. The exceptions file lists them: the
check, the reason and the instruction name, separated by tabs. Those that did not
apply are written to the file <unused>, for the caller to check that others needed them.
"""
import collections
import re
import subprocess
import sys

NOT_FEATURES = re.compile(r"(16bit-mode|32bit-mode|64bit-mode|harden|lvi|retpoline|seses|soft-float|x32$|tagged)")


def run(llvm, *arguments, stdin):
    result = subprocess.run([llvm + "/llvm-mc", "-triple=x86_64-linux-gnu", *arguments], input=stdin, capture_output=True, text=True)
    return result.stdout, result.stderr


def split_cases(output, count):
    """The lines after each .ident marker."""
    cases = [[] for _ in range(count)]
    current = None
    for line in output.splitlines():
        if match := re.fullmatch(r'\s*\.ident\s+"(\d+)"', line):
            current = cases[int(match[1])]
        elif current is not None and line.strip():
            current.append(line)
    return cases


def split_encoding(encoding):
    """The bytes as input for the disassembler, and the value and kind of each fixup."""
    code, _, fixups = encoding[1:].partition("]")
    code = code.split(",")
    result = []
    for offset, value, kind in re.findall(r"fixup \w - offset: (\d+), value: (.*?), kind: (\w+)", fixups):
        # Offsets start at the end of the instruction, not of the field.
        behind = len(code) - int(offset) - 4
        if kind.startswith("reloc_riprel") and value.endswith("-%d" % behind):
            value = value[:value.rindex("-")]
        result.append((value, kind))
    return " ".join(re.sub(r"'.'", "", byte) if byte.startswith("0x") else "0x00" for byte in code), result


def same_fixups(own, other):
    if len(own) != len(other):
        return False
    for (own_value, own_kind), (other_value, other_kind) in zip(own, other):
        # The assembler starts with short immediates and branches and relaxes them.
        kinds = {own_kind} | ({"FK_Data_1"} if own_kind in ("FK_Data_2", "FK_Data_4", "reloc_signed_4byte") else set())
        kinds |= {"FK_PCRel_1"} if own_kind.startswith("FK_PCRel") or own_kind == "reloc_branch_4byte_pcrel" else set()
        if own_value != other_value or other_kind not in kinds:
            return False
    return True


def disassemble(llvm, attributes, encodings):
    # The brackets keep a bad case from affecting the next one, and "int $123" separates them.
    source = "".join("[0xcd 0x7b]\n[%s]\n" % split_encoding(encoding)[0] for encoding in encodings)
    output, _ = run(llvm, "--disassemble", attributes, stdin=source)
    result = [normalize(" ".join(text.split("\n"))) for text in re.split(r"\bint\s+\$123\b", output)[1:]]
    assert len(result) == len(encodings), (len(result), len(encodings))
    return result


def normalize(text):
    return re.sub(r"\s+", " ", re.sub(r"\s#+ (?!encoding: ).*", "", text)).strip()


def without_shift_count(text):
    """There are separate instructions for shifts by one."""
    return re.sub(r"^((?:\{\w+\} )?(?:rol|ror|rcl|rcr|shl|shr|sar)[bwlq] )\$1, ", r"\1", text)


def is_commuted(text, encoding, other_text, other_encoding):
    """The assembler swaps the sources of commutable instructions if that allows a two-byte VEX prefix."""
    def swap(text):
        return re.sub(r"(%[xy]mm\d+), (%[xy]mm\d+), (%[xy]mm\d+)$", r"\2, \1, \3", text)
    return encoding.startswith(("[0xc4", "[0x62")) and other_encoding.startswith("[0xc5") and swap(text) == other_text


def same_text(name, text, decoded):
    """The disassembler zero-extends immediates of up to 32 bits, and prints the index that stands for none if the base is r20 or r28."""
    if text == decoded:
        return True
    bits = 16 if "16" in name else 32

    def canonical(text):
        return re.sub(r"\$(-?\d+)", lambda match: "$%d" % (int(match[1]) % (1 << bits)), re.sub(r"(%r(?:20|28)d?),%[re]iz\)", r"\1)", text))
    return canonical(text) == canonical(decoded)


def main():
    llvm, cases_path, exceptions_path, unused_path = sys.argv[1:]
    features = subprocess.run([llvm + "/llvm-mc", "-triple=x86_64-linux-gnu", "-mattr=help", "/dev/null"], capture_output=True, text=True).stderr
    features = re.findall(r"^  (\S+) +- ", features.split("Available features")[1], re.M)
    attributes = "-mattr=" + ",".join("+" + feature for feature in features if not NOT_FEATURES.match(feature))

    cases = [line.rstrip("\n").split("|") for line in open(cases_path)]
    source = "".join('.ident "%d"\n%s\n' % (number, text) for number, (_, text, _) in enumerate(cases))
    assembled, errors = run(llvm, attributes, "-show-encoding", stdin=source)
    assembled = split_cases(assembled, len(cases))
    source_errors = {}
    for line, message in re.findall(r"^<stdin>:(\d+):\d+: error: (.*)$", errors, re.M):
        source_errors[(int(line) - 1) // 2] = message

    disassembled = disassemble(llvm, attributes, [encoding for _, _, encoding in cases])

    exceptions = {}
    for line in open(exceptions_path):
        if not line.startswith("#"):
            check, reason, name = line.rstrip("\n").split("\t")
            exceptions[check, name] = reason
    unused = set(exceptions)
    failures = collections.defaultdict(list)

    def check(kind, name, expected, actual, passed):
        if passed:
            return
        if (kind, name) in exceptions:
            unused.discard((kind, name))
        else:
            failures[name].append((kind, expected, actual))

    different = []
    for number, (name, text, encoding) in enumerate(cases):
        text = normalize(text)
        if "fixup" not in encoding:
            decoded = disassembled[number]
            check("disassembler", name, text + " " + encoding, decoded, same_text(name, text, decoded))
        expected = text + " encoding: " + encoding
        if number in source_errors:
            # The assembler counts what the encoder does not care about.
            too_long = source_errors[number].startswith("instruction length exceeds") and encoding.partition("]")[0].count(",") >= 15
            check("assembler", name, expected, "error: " + source_errors[number], too_long)
            continue
        lines = [line if n == 0 else line.replace("#", "", 1) for n, line in enumerate(assembled[number])]
        # The others are comments on what the instruction does.
        lines = [normalize(line) for n, line in enumerate(lines) if n == 0 or line.lstrip().startswith(("encoding: ", "fixup "))]
        actual = " ".join(lines).replace(" # encoding: ", " encoding: ")
        if actual != expected:
            different.append((name, expected, encoding, actual, actual.partition(" encoding: ")[2], disassembled[number]))

    # The assembler can prefer another encoding, as long as it means the same.
    decoded = disassemble(llvm, attributes, [item[4] for item in different])
    for (name, expected, encoding, actual, actual_encoding, own_decoded), other_decoded in zip(different, decoded):
        same = same_fixups(split_encoding(encoding)[1], split_encoding(actual_encoding)[1]) and same_text(
            name, without_shift_count(own_decoded), without_shift_count(other_decoded))
        same = same or is_commuted(own_decoded, encoding, other_decoded, actual_encoding)
        check("assembler", name, expected, actual, same)

    for name, items in failures.items():
        for check, expected, actual in items:
            print("%s\t%s\n\t%s\n\t%s" % (name, check, expected, actual))
    with open(unused_path, "w") as file:
        file.writelines("%s %s\n" % key for key in sorted(unused))
    print("%d cases, %d instructions failed" % (len(cases), len(failures)), file=sys.stderr)
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
