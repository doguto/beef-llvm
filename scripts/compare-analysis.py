#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Compares what printer passes write to stderr with upstream's opt.

usage: compare-analysis.py <pipeline> <glob under llvm/test>...

Files that upstream or bllc do not accept are left out; bllc's own handling of them is checked by compare-ir.py.
"""
import collections
import concurrent.futures
import glob
import os
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
TOOLCHAIN = pathlib.Path(os.environ.get("BEEF_LLVM_TOOLCHAIN", ROOT / ".toolchain"))
BLLC = os.environ.get("BLLC", str(ROOT / "build/Release_Linux64/bllc/bllc"))
TESTS = str(TOOLCHAIN / "llvm-project/llvm/test") + "/"


def compare(path):
    pipeline = "-passes=" + sys.argv[1]
    ours = subprocess.run([BLLC, "-emit-llvm", "-disable-verify", "-o", "/dev/null", pipeline, path], capture_output=True, timeout=300)
    if ours.returncode == 1:
        return "skipped", ""
    if ours.returncode != 0:
        return "crash", ours.stderr.decode()[-500:]
    theirs = subprocess.run([TOOLCHAIN / "llvm/bin/opt", "-disable-output", "-disable-verify", pipeline, path],
                            capture_output=True, timeout=300)
    if theirs.returncode != 0:
        return "skipped", ""
    if ours.stderr == theirs.stderr:
        return "same", ""
    for number, (a, b) in enumerate(zip(theirs.stderr.split(b"\n"), ours.stderr.split(b"\n"))):
        if a != b:
            return "diff", "line %d\n   want %s\n   got  %s" % (number + 1, a.decode()[:300], b.decode()[:300])
    return "diff", "length"


def main():
    files = sorted({file for pattern in sys.argv[2:] for file in glob.glob(TESTS + pattern, recursive=True)})
    assert files
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as executor:
        results = list(executor.map(compare, files))
    for file, (result, detail) in zip(files, results):
        if result in ("diff", "crash"):
            print(result, file[len(TESTS):], detail)
    counts = collections.Counter(result for result, _ in results)
    print(sys.argv[1], dict(counts))
    return int(counts["diff"] + counts["crash"] > 0 or counts["same"] == 0)


if __name__ == "__main__":
    sys.exit(main())
