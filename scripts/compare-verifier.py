#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Checks that bllc accepts the same .ll files as upstream's opt and reports the same broken rules.

usage: compare-verifier.py [--update] <expectation file>

The expectation file starts with "glob <pattern>" lines, relative to llvm/test, and goes on with every input whose result
differs: "<result> <path>[:<variant>]". Files made for split-file or sed count as several inputs. The check fails when the
results differ from the list in either direction; --update rewrites it. Results:
  unsupported  bllc names something it does not support yet
  reject       only bllc reports an error
  accept       only upstream reports an error
  messages     both agree, but not on the rules that are broken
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


def variants(path):
    text = pathlib.Path(path).read_bytes().decode("latin1")
    parts = re.split(r"(?m)^(?:;|//)--- (\S+).*\n", text)
    if len(parts) > 1:
        return [(name, part) for name, part in zip(parts[1::2], parts[2::2]) if name.endswith(".ll")]
    substitutions = re.findall(r"RUN: sed (?:-e )?['\"]?s([/#,|])(.*?)\1(.*?)\1", text)
    if substitutions:
        return [(old, re.sub(old, new, text)) for _, old, new in dict.fromkeys(substitutions)]
    return [("", text)]


def oracle(data):
    path = CACHE / ("verify-" + hashlib.sha256(data).hexdigest())
    if path.exists():
        return json.loads(path.read_text())
    process = subprocess.run([ORACLE / "opt", "-passes=verify", "-disable-output"], input=data, capture_output=True)
    result = [process.returncode == 0, process.stderr.decode("latin1")]
    CACHE.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(".%d" % os.getpid())
    temporary.write_text(json.dumps(result))
    temporary.replace(path)
    return result


def messages(text):
    """Leaves out the values and nodes that follow each message, which bllc describes in less detail."""
    value = r"\s|!|; |\d+$|depth=|(ptr|i\d+|label|void|token|metadata|declare|define|half|float|double|x86_amx|target|tail|br|ret)\b|[<{\[%@#}]|$"
    ends = r"(\S*/)?(bllc|opt|LLVM ERROR|warning|Stack dump|PLEASE)\b"
    return [line for line in text.split("\n") if not re.match(value, line) and not re.match(ends, line)]


def compare(item):
    data = item[2].encode("latin1")
    accepted, expected = oracle(data)
    try:
        ours = subprocess.run([BLLC, "-emit-llvm", "-passes=verify", "-o", "/dev/null"], input=data, capture_output=True, timeout=300)
    except subprocess.TimeoutExpired:
        return "crash", "timeout"
    error = ours.stderr.decode("latin1")
    if ours.returncode not in (0, 1):
        return "crash", error[-300:]
    if "not supported yet" in error and "not supported yet" not in expected:
        return "unsupported", error
    if accepted != (ours.returncode == 0):
        return ("reject", error) if accepted else ("accept", expected)
    # A syntax error is worded differently.
    if ": error: " in expected.split("\n")[0]:
        return "same", ""
    if messages(error) == messages(expected):
        return "same", ""
    return "messages", "want %s\n   got  %s" % (messages(expected)[:6], messages(error)[:6])


def main():
    update = sys.argv[1] == "--update"
    expectation = pathlib.Path(sys.argv[-1])
    lines = expectation.read_text().splitlines()
    patterns = [line for line in lines if line.startswith("glob ")]
    expected = {line for line in lines if line and not line.startswith("glob ")}
    files = sorted({file for pattern in patterns for file in glob.glob(TESTS + pattern[5:], recursive=True)})
    items = [(file, name, text) for file in files for name, text in variants(file)]
    assert items
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as executor:
        results = list(executor.map(compare, items))
    actual = {}
    for (file, name, _), (result, detail) in zip(items, results):
        if result != "same":
            actual["%s %s%s" % (result, file[len(TESTS):], ":" + name if name else "")] = detail
    print(expectation.name, dict(collections.Counter(result for result, _ in results)))
    if update:
        expectation.write_text("\n".join(patterns + sorted(actual)) + "\n")
        return 0
    for line in sorted(expected - set(actual)):
        print("no longer:", line)
    for line in sorted(set(actual) - expected):
        print("unexpected:", line, "\n  ", actual[line][:700])
    return int(set(actual) != expected)


if __name__ == "__main__":
    sys.exit(main())
