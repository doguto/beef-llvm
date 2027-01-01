#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Checks that blprofdata or blcov does the same as llvm-profdata or llvm-cov, byte for byte, for the commands in upstream's tests.

usage: compare-profdata.py [--update | --show <text>] <expectation file>

The expectation file starts with settings: "tool <upstream's> <ours>" names the tools, which are llvm-profdata and blprofdata
without it. "command <name>" limits the check to the commands of the tool with that name. "test <pattern>" names tests in
llvm/test, whose RUN lines with the tool are run by both. The tools have directories of their own for the files they write. After each command ours starts again
from upstream's files, so that one difference does not lead to others. The file goes on with every command that has another
result: "<result> <test>:<number of the command>". The check fails when that list differs from the results in either
direction; --update rewrites it, and --show prints the differences for the tests whose name contains the text. Results:
  unsupported  our tool says that it does not support something
  file         a file that the command writes differs
  output       standard output differs
  messages     standard error differs
  status       only the exit status differs
  crash        our tool crashed or took too long
"""
import collections
import concurrent.futures
import difflib
import fnmatch
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
TOOLCHAIN = pathlib.Path(os.environ.get("BEEF_LLVM_TOOLCHAIN", ROOT / ".toolchain")).resolve()
TESTS = TOOLCHAIN / "llvm-project/llvm/test"
ORACLE = TOOLCHAIN / "llvm/bin"
# The names of upstream's tool and ours, and the commands to compare; the expectation file can change them.
THEIRS, OURS, COMMANDS = "llvm-profdata", "blprofdata", set()


def commands(test):
    text = re.sub(r"\\\n\s*(?:#|//|;|@|!)*\s*RUN:", " ", test.read_text(errors="replace"))
    for line in re.findall(r"RUN:(.*)", text):
        for part in line.split("&&"):
            part = re.sub(r"\|\s*(?:not\s+)?FileCheck[^|]*", "", part).strip()
            part = re.sub(r"^(?:not\s+(?:--crash\s+)?)", "", part)
            part = re.sub(r"2>&1", "", part)
            if part and not re.match(r"FileCheck|count|diff|cmp", part):
                yield part


def snapshot(directory):
    return {path.relative_to(directory).as_posix(): path.read_bytes() for path in sorted(directory.rglob("*")) if path.is_file()}


def run(tool, command, test, directory):
    names = {"%s": str(test), "%S": str(test.parent), "%p": str(test.parent), "%t": "t", "%T": ".", "%%": "%", "%python": sys.executable}
    command = re.sub(r"%(?:python|[sSptT%])", lambda match: names[match[0]], command)
    command = re.sub(r"(?<![\w/-])" + THEIRS + r"(?=\s)", str(tool), command)
    environment = dict(os.environ, PATH=f"{ORACLE}:{os.environ['PATH']}", TZ="UTC")
    try:
        process = subprocess.run(["bash", "-o", "pipefail", "-c", command], cwd=directory, capture_output=True, timeout=60, env=environment)
    except subprocess.TimeoutExpired:
        return "timeout", b"", b""
    errors = re.sub(rf"(?<![\w/-])(?:{THEIRS}|{OURS})(?![\w/-])".encode(), b"tool", process.stderr.replace(str(tool).encode(), b"tool"))
    return process.returncode, process.stdout, errors


def compare(name):
    """(number, command, result, lines of the difference)"""
    test = TESTS / name
    ours = pathlib.Path(os.environ.get("BIN", ROOT / "build/Release_Linux64" / OURS)) / OURS
    results = []
    with tempfile.TemporaryDirectory() as temporary:
        want, got = pathlib.Path(temporary, "want"), pathlib.Path(temporary, "got")
        want.mkdir()
        got.mkdir()
        for number, command in enumerate(commands(test)):
            expected = run(ORACLE / THEIRS, command, test, want)
            used = re.search(r"(?<![\w/-])" + THEIRS + r"\s+([\w-]+)", command)
            if used and (not COMMANDS or used[1] in COMMANDS):
                actual = run(ours, command, test, got)
                files = snapshot(want), snapshot(got)
                changed = sorted(path for path in files[0].keys() | files[1].keys() if files[0].get(path) != files[1].get(path))
                if actual[0] == "timeout" or actual[0] in (134, 139) or actual[0] < 0 or b"FATAL APPLICATION ERROR" in actual[2]:
                    result = "crash"
                elif re.search(rb"not supported yet| files are not supported", actual[2]):
                    result = "unsupported"
                else:
                    result = "file" if changed else "output" if expected[1] != actual[1] else "messages" if expected[2] != actual[2] else "status"
                if changed or expected != actual:
                    pairs = [(path, files[0].get(path, b""), files[1].get(path, b"")) for path in changed]
                    pairs += [("stdout", expected[1], actual[1]), ("stderr", expected[2], actual[2])]
                    lines = [f"status {expected[0]} {actual[0]}"]
                    for title, one, other in pairs:
                        if one != other:
                            one, other = (text.decode("utf-8", "backslashreplace").split("\n") for text in (one, other))
                            lines += [title] + list(difflib.unified_diff(one, other, "want", "got", lineterm="", n=0))[2:40]
                    results.append((number, command, result, lines))
            else:
                actual, changed = expected, []
            if expected == actual and not changed:
                results.append((number, command, "same", []))
            shutil.rmtree(got)
            shutil.copytree(want, got)
    return results


def main():
    global THEIRS, OURS, TESTS
    show = sys.argv[2] if sys.argv[1] == "--show" else None
    expectation = pathlib.Path(sys.argv[-1])
    lines = expectation.read_text().splitlines()
    header = [line for line in lines if line.startswith(("#", "test ", "tool ", "command "))]
    expected = set(lines) - set(header)
    for line in header:
        if line.startswith("tool "):
            THEIRS, OURS = line.split()[1:]
        elif line.startswith("command "):
            COMMANDS.add(line.split()[1])
    missing = [line[5:] for line in header if line.startswith("test ") and not list(TESTS.glob(line[5:]))]
    unpacked = tempfile.TemporaryDirectory()
    if missing:
        # An older checkout of upstream can lack the directory; git still has it.
        directories = sorted({"llvm/test/" + path.rsplit("/", 1)[0] for path in missing})
        archive = subprocess.run(["git", "-C", TOOLCHAIN / "llvm-project", "archive", "HEAD", *directories], stdout=subprocess.PIPE, check=True).stdout
        subprocess.run(["tar", "x", "-C", unpacked.name], input=archive, check=True)
        TESTS = pathlib.Path(unpacked.name, "llvm/test")
    tests = sorted({path.relative_to(TESTS).as_posix() for line in header if line.startswith("test ") for path in TESTS.glob(line[5:])})
    tests = [test for test in tests if "/Inputs/" not in test and (show is None or show in test)]
    actual = {}
    counts = collections.Counter()
    with concurrent.futures.ThreadPoolExecutor(2) as executor:
        for test, results in zip(tests, executor.map(compare, tests)):
            for number, command, result, difference in results:
                counts[result] += 1
                if result != "same":
                    actual[f"{result} {test}:{number}"] = [command] + difference
    print(expectation.name, len(tests), "tests", dict(counts))
    wanted = actual if show is not None else sorted(set(actual) - expected)[:30]
    if sys.argv[1] == "--update":
        expectation.write_text("\n".join(header + sorted(actual)) + "\n")
        return 0
    for line in wanted:
        print(line + "\n" + "\n".join("    " + text[:240] for text in actual[line][:None if show else 12]))
    if show is not None:
        return 0
    for line in sorted(expected - set(actual)):
        print("no longer:", line)
    return int(set(actual) != expected)


if __name__ == "__main__":
    sys.exit(main())
