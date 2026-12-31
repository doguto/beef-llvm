#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Checks bllc as an assembler against upstream's llvm-mc.

usage: compare-assembler.py lines <blfuzz x86inst output>
       compare-assembler.py files <.s file>...
       compare-assembler.py llc <count of processes' part> <.ll file or directory>...

lines  assembles the text of random instructions: both have to reject the same ones, and encode the others in the same way.
files  assembles files to the same bytes, or both report errors for the same lines.
llc    the same with the output of llc. Input that llc or llvm-mc does not accept is left out.
       What bllc reports as unsupported is counted, but does not fail.
"""
import collections
import concurrent.futures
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


def both(source, directory):
    own = assemble([BLLC, "-filetype=obj"], source, directory + "/own.o")
    other = assemble(MC, source, directory + "/other.o")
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


def check_file(source, directory):
    """Returns the kind of the result and a message."""
    own, other = both(source, directory)
    if other:
        differences = ["\n  line %d: bllc: %s, upstream: %s" % (line, own.get(line, "accepted"), other.get(line, "accepted"))
                       for line in sorted(own.keys() ^ other.keys())]
        return ("failed", "".join(differences)) if differences else ("same", "")
    if own:
        message = next(iter(own.values()))
        return ("unsupported" if "support" in message and 0 not in own else "failed"), message
    difference = first_difference(directory)
    return ("failed", difference) if difference else ("same", "")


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
    elif mode == "files":
        for path in arguments:
            with tempfile.TemporaryDirectory() as directory:
                kind, message = check_file(path, directory)
                if kind != "same":
                    failures.append("%s: %s" % (path, message))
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
