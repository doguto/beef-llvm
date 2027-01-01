#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Builds the selection graphs of upstream's tests for x86-64 ELF and has bllc check them.

usage: compare-graphs.py [--combine] [--jobs=<n>] check [--update] <expectation file>
       compare-graphs.py [--combine] [--jobs=<n>] run <.ll file>...
       compare-graphs.py [--combine] [--jobs=<n>] random <first seed> <count>

run and random (see random-ir.py) have bllc interpret the graphs of whole programs, at several levels, and compare what
that prints with the program that llc makes.

check only builds the graphs. A test is compiled with the triple, processor and features of the first of its RUN lines that is for x86-64 ELF.
The expectation file has lines "glob <pattern>" and one line for each file that fails, with the reason after a colon:
  unsupported  bllc names something it does not support
  graph        a graph is wrong
  crash        bllc ended in another way
With --combine, the graphs are checked or run after the first run of the combiner.
Files that llc rejects with the same options are left out.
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
LLC = TOOLCHAIN / "llvm/bin/llc"
BLLC = os.environ.get("BLLC", str(ROOT / "build/Release_Linux64/bllc/bllc"))
TESTS = str(TOOLCHAIN / "llvm-project/llvm/test") + "/"
COMBINE = ["-isel-combine"] if "--combine" in sys.argv else []
CHECK = ["-isel-names"] if "--select" in sys.argv else ["-isel-check", *COMBINE]
OTHER_SYSTEM = re.compile("darwin|macos|apple|ios|win32|windows|mingw|cygwin|uefi|coff|macho|gnux32|x32")


def options_of(path):
    """What bllc gets for the first RUN line that fits, or nothing."""
    text = re.sub(r"\\\s*\n\s*;\s*RUN:", " ", pathlib.Path(path).read_text("latin1"))
    in_file = re.search(r'^target triple = "([^"]*)"', text, re.M)
    for line in re.findall(r";\s*RUN:(.*)", text):
        command = next((part for part in line.split("|") if re.search(r"(^|\s)llc(\s|$)", part)), None)
        if command is None or "not " in command or "global-isel" in command or "fast-isel" in command:
            continue
        try:
            words = shlex.split(command.replace("%s", "").replace("<", " "))
        except ValueError:
            continue
        values, position = {}, 0
        while position < len(words):
            match = re.fullmatch(r"--?(mtriple|march|mcpu|mattr|relocation-model|code-model)(?:=(.*))?", words[position])
            if match:
                value = match[2]
                if value is None:
                    position += 1
                    value = words[position] if position < len(words) else ""
                values[match[1]] = value if match[1] not in values or match[1] != "mattr" else values["mattr"] + "," + value
            elif re.fullmatch("--?O[0-3]", words[position]):
                values["O"] = words[position][-1]
            position += 1
        triple = values.get("mtriple") or (in_file[1] if in_file else "x86_64-unknown-linux-gnu")
        if values.get("march") in ("x86-64", "x86_64"):
            triple = re.sub("^[^-]*", "x86_64", triple)
        elif "march" in values:
            continue
        if not re.match("x86_64|x86-64|amd64", triple) or OTHER_SYSTEM.search(triple):
            continue
        result = ["-mtriple=" + triple] + ["-%s=%s" % (name, value) for name, value in values.items() if name in ("mcpu", "mattr", "relocation-model", "code-model")]
        return result + (["-O" + values["O"]] if "O" in values else [])
    return None


def check(path):
    options = options_of(path)
    if options is None:
        return "skipped", ""
    try:
        result = subprocess.run([BLLC, *CHECK, *options, path], capture_output=True, timeout=300)
    except subprocess.TimeoutExpired:
        return "crash", "timeout"
    if result.returncode == 0:
        return "ok", ""
    if subprocess.run([LLC, *options, path, "-o", "/dev/null"], capture_output=True).returncode != 0:
        return "skipped", ""
    lines = [line for line in result.stderr.decode("latin1").splitlines() if line.strip()] or [""]
    if result.returncode != 1 or "FATAL" in lines[0] or "ssert" in lines[0]:
        assertion = next((line for line in lines if "ssert" in line), "signal")
        return "crash", assertion
    if lines[-1].endswith("wrong graphs"):
        return "graph", lines[0].split(": ")[1]
    return "unsupported", re.sub(r"^\S*\.ll:[\d:]* ", "", lines[0].replace("bllc: ", "")).replace("LLVM ERROR: ", "")


def interpret(path):
    with tempfile.TemporaryDirectory() as directory:
        base = directory + "/program"
        subprocess.run([LLC, "-relocation-model=pic", "-filetype=obj", path, "-o", base + ".o"], check=True)
        subprocess.run(["c++", base + ".o", "-o", base], check=True)
        expected = subprocess.run([base], capture_output=True, timeout=300)
        for options in ([], ["-O0"], ["-relocation-model=pic", "-O1"]):
            try:
                result = subprocess.run([BLLC, "-isel-run", *COMBINE, *options, path], capture_output=True, timeout=300)
            except subprocess.TimeoutExpired:
                return "%s %s: timeout" % (path, options)
            if (result.returncode, result.stdout) != (expected.returncode, expected.stdout):
                return "%s %s: %s" % (path, options, result.stderr.decode("latin1").strip()[:200] or "the output differs")
    return None


def interpret_random(seed):
    source = subprocess.run([sys.executable, ROOT / "scripts/random-ir.py", str(seed)], capture_output=True, check=True)
    with tempfile.NamedTemporaryFile(suffix=".ll") as file:
        file.write(source.stdout)
        file.flush()
        problem = interpret(file.name)
    return problem and "seed %d, %s" % (seed, problem)


def main():
    arguments = sys.argv[1:]
    jobs = next((int(argument[7:]) for argument in arguments if argument.startswith("--jobs=")), os.cpu_count())
    mode, *arguments = [argument for argument in arguments if argument not in ("--combine", "--select") and not argument.startswith("--jobs=")]
    if mode != "check":
        items = arguments if mode == "run" else range(int(arguments[0]), int(arguments[0]) + int(arguments[1]))
        assert items
        with concurrent.futures.ThreadPoolExecutor(jobs) as executor:
            problems = list(filter(None, executor.map(interpret if mode == "run" else interpret_random, items)))
        print("%s: %d of %d agree" % (mode, len(items) - len(problems), len(items)))
        print("\n".join(problems), end="\n" if problems else "")
        return int(bool(problems))
    expectation = pathlib.Path(arguments[-1])
    lines = expectation.read_text().splitlines()
    patterns = [line for line in lines if line.startswith("glob ")]
    expected = {line for line in lines if line and not line.startswith("glob ")}
    files = sorted({file for pattern in patterns for file in glob.glob(TESTS + pattern[5:], recursive=True)})
    assert files
    with concurrent.futures.ThreadPoolExecutor(jobs) as executor:
        results = list(executor.map(check, files))
    actual = {"%s %s: %s" % (kind, file[len(TESTS):], reason[:160]) for (kind, reason), file in zip(results, files) if kind not in ("ok", "skipped")}
    print(expectation.name, dict(collections.Counter(kind for kind, _ in results)))
    if "--update" in arguments:
        expectation.write_text("\n".join(patterns + sorted(actual)) + "\n")
        return 0
    problems = ["no longer: " + line for line in sorted(expected - actual)] + ["unexpected: " + line for line in sorted(actual - expected)]
    print("\n".join(problems[:200]), end="\n" if problems else "")
    return int(bool(problems))


if __name__ == "__main__":
    sys.exit(main())
