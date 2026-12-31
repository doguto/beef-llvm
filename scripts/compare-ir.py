#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Reads .ll files with bllc and compares the printed module with upstream's.

usage: compare-ir.py [--update] <expectation file>

The expectation file starts with "glob <pattern>" lines, relative to llvm/test. The rest lists every file whose result is
not the same as upstream's: "<result> <path>". The check fails when the results differ from the list in either direction;
--update rewrites it. Results:
  unsupported  bllc names something it does not support yet
  reject       bllc reports an error, upstream does not
  accept       upstream reports an error, bllc does not
  diff         the texts differ
  crash        bllc ended in another way
"""
import collections
import concurrent.futures
import glob
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
TOOLCHAIN = pathlib.Path(os.environ.get("BEEF_LLVM_TOOLCHAIN", ROOT / ".toolchain"))
ORACLE = TOOLCHAIN / "llvm/bin"
BLLC = os.environ.get("BLLC", str(ROOT / "build/Release_Linux64/bllc/bllc"))
TESTS = str(TOOLCHAIN / "llvm-project/llvm/test") + "/"
CACHE = ROOT / "build/oracle-cache"


# Some inputs take upstream ten seconds as well, and the tests share the machine.
def run(command, data, timeout=240):
    try:
        result = subprocess.run(command, input=data, capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return "timeout", "", ""
    return result.returncode, result.stdout.decode("latin1"), result.stderr.decode("latin1")


def run_with_tail(command, data, timeout=240):
    """Like run, but keeps only the end of the messages, which can be gigabytes."""
    with subprocess.Popen(["tail", "-c", "65536"], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as tail:
        try:
            result = subprocess.run(command, input=data, stdout=subprocess.PIPE, stderr=tail.stdin, timeout=timeout)
        except subprocess.TimeoutExpired:
            result = None
        messages = tail.communicate()[0].decode("latin1")
    return (result.returncode, result.stdout.decode("latin1"), messages) if result else ("timeout", "", "")


def oracle(data):
    """What opt prints, and what survives a round trip through bitcode. Kept on disk, as upstream never changes."""
    path = CACHE / hashlib.sha256(data).hexdigest()
    if path.exists():
        return json.loads(path.read_text())
    # opt merges types with the same identifier and llvm-dis upgrades data layouts, so there are two right answers.
    opt = run([ORACLE / "opt", "-S", "-disable-verify", "-o", "-"], data)
    bitcode = subprocess.run([ORACLE / "llvm-as", "-disable-verify", "-o", "-"], input=data, capture_output=True)
    text = run([ORACLE / "llvm-dis"], bitcode.stdout) if bitcode.returncode == 0 else [1, "", ""]
    result = [opt[0] == 0, opt[1], text[1] if text[0] == 0 else ""]
    CACHE.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(".%d" % os.getpid())
    temporary.write_text(json.dumps(result))
    temporary.replace(path)
    return result


def normalize(text):
    """Orders predecessor comments, which depend on the order of use lists."""
    lines = []
    for line in text.split("\n"):
        if match := re.match(r"(.*?) *(; preds = )(.*)$", line):
            line = "%s %s%s" % (match[1], match[2], ", ".join(sorted(match[3].split(", "))))
        lines.append(line)
    return "\n".join(lines)


def compare(path):
    data = pathlib.Path(path).read_bytes()
    accepted, printed, round_trip = oracle(data)
    code, output, error = run([BLLC, "-emit-llvm", "-disable-verify"], data)
    if code == 1:
        return ("unsupported" if "not supported yet" in error else "reject") if accepted else "same"
    if code != 0:
        return "crash"
    if not accepted:
        return "accept"
    return "same" if normalize(output) in (normalize(printed), normalize(round_trip)) else "diff"


def main():
    update = sys.argv[1] == "--update"
    expectation = pathlib.Path(sys.argv[-1])
    lines = expectation.read_text().splitlines()
    patterns = [line for line in lines if line.startswith("glob ")]
    expected = {line for line in lines if line and not line.startswith("glob ")}
    files = sorted({file for pattern in patterns for file in glob.glob(TESTS + pattern[5:], recursive=True)})
    assert files
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as executor:
        results = list(executor.map(compare, files))
    actual = {"%s %s" % (result, file[len(TESTS):]) for result, file in zip(results, files) if result != "same"}
    print(expectation.name, dict(collections.Counter(results)))
    if update:
        expectation.write_text("\n".join(patterns + sorted(actual)) + "\n")
        return 0
    for line in sorted(expected - actual):
        print("no longer:", line)
    for line in sorted(actual - expected):
        print("unexpected:", line)
    return int(actual != expected)


if __name__ == "__main__":
    sys.exit(main())
