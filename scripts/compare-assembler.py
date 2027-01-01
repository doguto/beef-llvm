#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Checks bllc as an assembler against upstream's llvm-mc.

usage: compare-assembler.py lines <blfuzz x86inst output>
       compare-assembler.py text <blfuzz x86inst output>
       compare-assembler.py files <.s file>...
       compare-assembler.py exact <.s file>...
       compare-assembler.py llc <count of processes' part> <.ll file or directory>...

lines  assembles the text of random instructions: both have to reject the same ones, and encode the others in the same way.
text   prints random instructions in both syntaxes, with comments on them and their encoding, and reads those in Intel syntax.
files  assembles files to the same bytes, or both report errors for the same lines. Each line "# options: ..." of a file is a run of its own.
exact  checks that both print the same text in both syntaxes, or the same errors.
llc    the same as files with the output of llc. Input that llc or llvm-mc does not accept is left out.
       What bllc reports as unsupported is counted, but does not fail.
"""
import collections
import concurrent.futures
import itertools
import os
import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
TOOLCHAIN = pathlib.Path(os.environ.get("BEEF_LLVM_TOOLCHAIN", ROOT / ".toolchain"))
ORACLE = pathlib.Path(os.environ.get("ORACLE", TOOLCHAIN / "llvm/bin"))
BLLC = os.environ.get("BLLC", str(ROOT / "build/Release_Linux64/bllc/bllc"))
MC = [ORACLE / "llvm-mc", "-triple=x86_64-linux-gnu", "-filetype=obj"]
# Object files of 4 GiB and more.
TOO_LARGE = ("big-array-init.ll", "global-with-max-align.ll")


def assemble(command, source, output):
    """Returns the lines with errors and the error output."""
    result = subprocess.run([*command, source, "-o", output], capture_output=True, text=True, errors="replace", timeout=300)
    errors = {int(line): message for line, message in re.findall(r"^(?:bllc: error: )?%s:(\d+):\d+: (?:error: )?(.*)$" % re.escape(source), result.stderr, re.M)
              if not message.startswith("warning:")}
    if result.returncode < 0 or (result.returncode != 0 and not errors):
        errors[0] = "exit code %d: %s" % (result.returncode, result.stderr[-300:])
    return errors if result.returncode != 0 else {}


def both(source, directory, options=()):
    own = assemble([BLLC, "-filetype=obj", *options], source, directory + "/own.o")
    other = assemble([*MC, *options], source, directory + "/other.o")
    return own, other


def disassemble(path):
    result = subprocess.run([ORACLE / "llvm-objdump", "-dr", path], capture_output=True, text=True)
    return result.stdout.splitlines()[2:]


def first_difference(directory):
    """None if the object files are the same."""
    own, other = (pathlib.Path(directory, name).read_bytes() for name in ("own.o", "other.o"))
    if own == other:
        return None
    for a, b in zip(disassemble(directory + "/own.o"), disassemble(directory + "/other.o")):
        if a != b:
            return "%s, but upstream has %s" % (" ".join(a.split()), " ".join(b.split()))
    return "the object files differ outside of the code"


def same_encodings(lines, directory):
    """Failures for lines both assemblers seem to accept. Some errors come without a line, which is then searched."""
    source = directory + "/input.s"
    pathlib.Path(source).write_text("\n".join(lines) + "\n")
    own, other = both(source, directory)
    if not own and not other:
        difference = first_difference(directory)
        return [difference] if difference else []
    if len(lines) > 1:
        half = len(lines) // 2
        return same_encodings(lines[:half], directory) + same_encodings(lines[half:], directory)
    return [] if own and other else ["%s: bllc: %s, upstream: %s" % (lines[0].strip(), own or "accepted", other or "accepted")]


def check_lines(path):
    lines = [line.split("|")[1] for line in open(path, encoding="latin1")]
    failures = []
    with tempfile.TemporaryDirectory() as directory:
        source = directory + "/input.s"
        pathlib.Path(source).write_text("\n".join(lines) + "\n")
        own, other = both(source, directory)
        for number in sorted(own.keys() ^ other.keys()):
            # Upstream's assembler does not know the names its printer uses for these.
            if number in own or not re.search(r"\bvcmp\w+bf16\b", lines[number - 1]):
                failures.append("%s: bllc: %s, upstream: %s" % (lines[number - 1].strip(), own.get(number, "accepted"), other.get(number, "accepted")))
        good = [line for number, line in enumerate(lines, 1) if number not in own and number not in other]
        failures += same_encodings(good, directory)
    print("%d instructions, %d accepted by both" % (len(lines), len(good)))
    return failures


PRINTERS = [BLLC], [ORACLE / "llvm-mc", "-triple=x86_64-linux-gnu"]


def print_lines(command, lines, directory):
    """The output for each line, or the errors by the number of their line."""
    source, output = directory + "/input.s", directory + "/output.s"
    pathlib.Path(source).write_text("".join('.ident "%d"\n%s\n' % item for item in enumerate(lines)))
    errors = {}
    for line, message in assemble(command, source, output).items():
        errors.setdefault((line - 1) // 2, message)
    if errors:
        return None, errors
    parts = re.split(r'^\t\.ident\t"\d+"\n', pathlib.Path(output).read_text(), flags=re.M)[1:]
    assert len(parts) == len(lines)
    return parts, {}


def compare_lines(title, lines, directory, *options):
    """What both print for the lines, the lines that upstream accepts with its output, and the differences."""
    failures = []
    # Errors in the encoding only show up once there are none in the syntax.
    while True:
        results = [print_lines([*command, *options], lines, directory) for command in PRINTERS]
        errors = [result[1] for result in results]
        if not any(errors):
            break
        for number, line in enumerate(lines):
            # Upstream does not read these comparisons as it prints them.
            known = number not in errors[0] and re.fullmatch(r"invalid instruction mnemonic 'vcmp\w+bf16'", errors[1].get(number, ""))
            if (number in errors[0]) != (number in errors[1]) and not known:
                failures.append("%s\n  bllc:     %s\n  upstream: %s" % (line.strip(), errors[0].get(number, "accepted"), errors[1].get(number, "accepted")))
        lines = [line for number, line in enumerate(lines) if number not in errors[0] and number not in errors[1]]
    own, other = results[0][0], results[1][0]
    print("%s: %d instructions accepted by both" % (title, len(lines)))
    failures += ["%s\n  bllc:     %s\n  upstream: %s" % (line.strip(), *map(str.strip, texts)) for line, *texts in zip(lines, own, other) if texts[0] != texts[1]]
    return other, failures


def check_text(path):
    lines = [line.split("|")[1] for line in open(path, encoding="latin1")]
    with tempfile.TemporaryDirectory() as directory:
        _, failures = compare_lines("AT&T syntax", lines, directory, "-show-encoding")
        text, more = compare_lines("AT&T to Intel syntax", lines, directory, "-output-asm-variant=1")
        # Without the comments, and in one line if there are two.
        lines = [";".join(line.split("#")[0].strip() for line in item.splitlines()) for item in text]
        _, last = compare_lines("Intel syntax", lines, directory, "-x86-asm-syntax=intel", "-output-asm-variant=0", "-show-encoding")
    return failures + more + last


def check_file(source, directory, options=()):
    """Returns the kind of the result and a message."""
    own, other = both(source, directory, options)
    if other:
        differences = ["\n  line %d: bllc: %s, upstream: %s" % (line, own.get(line, "accepted"), other.get(line, "accepted"))
                       for line in sorted(own.keys() ^ other.keys())]
        return ("failed", "".join(differences)) if differences else ("same", "")
    if own:
        message = next(iter(own.values()))
        return ("unsupported" if "support" in message and 0 not in own else "failed"), message
    difference = first_difference(directory)
    return ("failed", difference) if difference else ("same", "")


def check_exact(source, directory):
    """The first difference, or None."""
    results = []
    for command in PRINTERS:
        for variant in "01":
            output = pathlib.Path(directory) / "output.s"
            errors = assemble([*command, "-output-asm-variant=" + variant, "-show-encoding"], source, str(output))
            # Upstream also prints the comments and the blank lines of the source.
            results.append(sorted(errors.items()) or [line for line in output.read_text().splitlines() if not re.match(r"\s*(#|$)", line)])
    for own, other in zip(results[:2], results[2:]):
        for lines in itertools.zip_longest(own, other):
            if lines[0] != lines[1]:
                return "\n  bllc:     %s\n  upstream: %s" % lines
    return None


def check_llc(path):
    with tempfile.TemporaryDirectory() as directory:
        source = directory + "/input.s"
        try:
            if subprocess.run([ORACLE / "llc", "-relocation-model=pic", path, "-o", source], capture_output=True, timeout=300).returncode != 0:
                return path, "left out", ""
            if assemble(MC, source, directory + "/other.o"):
                return path, "left out", ""
            return path, *check_file(source, directory)
        except subprocess.TimeoutExpired:
            return path, "left out", "timeout"


def main():
    mode, *arguments = sys.argv[1:]
    failures = []
    if mode == "lines":
        failures = check_lines(arguments[0])
    elif mode == "text":
        failures = check_text(arguments[0])
    elif mode == "exact":
        for path in arguments:
            with tempfile.TemporaryDirectory() as directory:
                difference = check_exact(path, directory)
                if difference:
                    failures.append(path + ": " + difference)
        print("%d files with the same text" % len(arguments))
    elif mode == "files":
        for path in arguments:
            runs = re.findall(r"^# options:(.*)$", pathlib.Path(path).read_text(), re.M)
            for options in runs or [""]:
                with tempfile.TemporaryDirectory() as directory:
                    kind, message = check_file(path, directory, options.split())
                    if kind != "same":
                        failures.append("%s %s: %s" % (path, options, message))
        print("%d files" % len(arguments))
    else:
        every = int(arguments[0])
        paths = [str(path) for argument in arguments[1:] for path in (sorted(pathlib.Path(argument).rglob("*.ll")) if os.path.isdir(argument) else [argument])]
        paths = [path for path in paths[::every] if not path.endswith(TOO_LARGE)]
        counts = collections.Counter()
        reasons = collections.Counter()
        with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
            for path, kind, message in pool.map(check_llc, paths):
                counts[kind] += 1
                if kind == "unsupported":
                    reasons[message] += 1
                elif kind == "failed":
                    failures.append("%s: %s" % (path, message))
        print(", ".join("%d %s" % (count, kind) for kind, count in counts.most_common()))
        for reason, count in reasons.most_common():
            print("  %d %s" % (count, reason))
    for failure in failures[:60]:
        print("FAILED:", failure)
    if len(failures) > 60:
        print("... and %d more" % (len(failures) - 60))
    sys.exit(bool(failures))


main()
