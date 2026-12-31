#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Checks that bllc's options for code generation do the same as those of upstream's llc.

usage: compare-options.py [--update] <expectation file>

Runs the RUN lines of upstream's tests that have more options than the usual ones for the target, with ELF in place of
other formats. The first line of the expectation file, "from <pattern>", names the tests. The others are RUN lines that
do not give the same output, as "<result> <file> <options>":
  diff         the output is another one
  unsupported  bllc fails, but llc does not
  accept       llc fails, but bllc does not
"""
import collections
import concurrent.futures
import glob
import os
import pathlib
import re
import shlex
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
TOOLCHAIN = pathlib.Path(os.environ.get("BEEF_LLVM_TOOLCHAIN", ROOT / ".toolchain"))
LLC = os.environ.get("ORACLE", str(TOOLCHAIN / "llvm/bin")) + "/llc"
BLLC = os.environ.get("BLLC", str(ROOT / "build/Release_Linux64/bllc/bllc"))
TESTS = str(TOOLCHAIN / "llvm-project/llvm/test") + "/"
TRIPLE = "x86_64-unknown-linux-gnu"
# Other lists compare these.
USUAL = re.compile(r"-(mtriple|march|mcpu|mattr|O[0-3]|relocation-model|verify-machineinstrs|asm-verbose)(=|$)|-O[0-3]$")
SEPARATE = re.compile(r"-(march|mcpu|mattr|relocation-model|code-model|st(op|art)-(after|before)|run-pass|passes|x|exception-model|filetype)$")
# They only print something else, or exist only in builds with assertions.
IGNORED = re.compile(r"-(early-live-intervals|debug|debug-only|pass-remarks\S*|stats|terminal-rule)(=|$)")


def run_lines(path):
    """The options of every call of llc."""
    text = re.sub(r"\\\n[;#]\s*RUN:", "", pathlib.Path(path).read_text(errors="replace"))
    found = []
    for line in re.findall(r"RUN:(.*)", text):
        for command in re.split(r"\||&&", line):
            call = re.match(r"\s*(not )?(--crash )?llc\b(.*)", command)
            if not call or "%t" in call[3] or "%{" in call[3] or "%S" in call[3]:
                continue
            try:
                args = shlex.split(re.sub(r"2>&1|[<>]\s*\S+|2>\s*\S+", "", call[3]))
            except ValueError:
                continue
            options, is_unusual, i = [], False, 0
            while i < len(args):
                arg = args[i]
                i += 1
                if arg in ("%s", "-"):
                    continue
                if arg.startswith("-"):
                    arg = "-" + arg.lstrip("-")
                if arg == "-o":
                    i += 1
                    continue
                if SEPARATE.match(arg) and i < len(args):
                    options += [arg, args[i]]
                    is_unusual |= not USUAL.match(arg)
                    i += 1
                    continue
                if arg.startswith("-mtriple"):
                    i += arg == "-mtriple"
                    arg = "-mtriple=" + TRIPLE
                if arg.startswith("-march") or IGNORED.match(arg):
                    continue
                options.append(arg)
                is_unusual |= not USUAL.match(arg)
            if is_unusual and options not in found:
                found.append(options)
    return found


def compare(job):
    name, options = job
    text = pathlib.Path(TESTS + name).read_text(errors="replace")
    text = re.sub(r'target triple = "[^"]*"', f'target triple = "{TRIPLE}"', text)
    with tempfile.TemporaryDirectory() as directory:
        source = os.path.join(directory, os.path.basename(name))
        pathlib.Path(source).write_text(text)
        outputs = []
        for tool in (LLC, BLLC):
            try:
                result = subprocess.run([tool, source, "-o", "-", "-asm-verbose=0", *options], capture_output=True, stdin=subprocess.DEVNULL, timeout=300, cwd=directory)
                outputs.append(None if result.returncode else result.stdout)
            except subprocess.TimeoutExpired:
                outputs.append(b"timeout of " + tool.encode())
    expected, actual = outputs
    if expected is None:
        return "skipped" if actual is None else "accept"
    if actual is None:
        return "unsupported"
    return "same" if actual == expected else "diff"


def main():
    args = sys.argv[1:]
    update = args[:1] == ["--update"]
    if update:
        del args[0]
    if len(args) != 1:
        sys.exit(__doc__)
    path = pathlib.Path(args[0])
    head, *known = path.read_text().splitlines()
    pattern = head.split()[1]
    names = sorted(os.path.relpath(file, TESTS) for file in glob.glob(TESTS + pattern, recursive=True) if file.endswith((".ll", ".mir")))
    jobs = [(name, options) for name in names for options in run_lines(TESTS + name)]
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
        results = list(pool.map(compare, jobs))
    lines = sorted({f"{result} {name} {shlex.join(options)}" for (name, options), result in zip(jobs, results) if result not in ("same", "skipped")})
    print(path.name, dict(collections.Counter(results)))
    if update:
        path.write_text("\n".join([head, *lines]) + "\n")
        return 0
    for line in sorted(set(known) - set(lines)):
        print("no longer:", line)
    for line in sorted(set(lines) - set(known)):
        print("unexpected:", line)
    return set(known) != set(lines)


if __name__ == "__main__":
    sys.exit(main())
