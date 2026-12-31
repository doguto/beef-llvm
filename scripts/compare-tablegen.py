#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Compares bltblgen with llvm-tblgen on upstream's .td files.

usage: compare-tablegen.py [--update] <expectation file>

The expectation file starts with these lines:
  glob <pattern>      files to parse, relative to llvm/. Files under test/ run with the options of their RUN lines,
                      without the options that select a backend, and others with the include path of their directory.
  without <text>      leaves out files that contain a text
  action <options>    an action to run on every file. A "glob" or "without" after an action starts another group of files.
The rest lists every run whose result is not the same as upstream's: "<result> <action> <options> <path>". The check
fails when the results differ from the list in either direction; --update rewrites it. Results:
  status       only one of the two succeeds
  diff         the outputs differ
  message      the outputs are the same, but not the messages
  crash        bltblgen ended in another way
"""
import collections
import concurrent.futures
import glob
import hashlib
import json
import os
import pathlib
import re
import shlex
import subprocess
import sys
import threading

ROOT = pathlib.Path(__file__).resolve().parents[1]
TOOLCHAIN = pathlib.Path(os.environ.get("BEEF_LLVM_TOOLCHAIN", ROOT / ".toolchain"))
ORACLE = str(TOOLCHAIN / "llvm/bin/llvm-tblgen")
BLTBLGEN = os.environ.get("BLTBLGEN", str(ROOT / "build/Release_Linux64/bltblgen/bltblgen"))
CACHE = ROOT / "build/oracle-cache"
LLVM = str(TOOLCHAIN / "llvm-project/llvm") + "/"


def options_of(path):
    """The different sets of parser options that a file is meant to run with."""
    if "/test/" not in path:
        return [["-I", LLVM + "include", "-I", os.path.dirname(path)]]
    result = []
    text = open(path, encoding="latin1").read().replace("\\\n", " ")
    for line in re.findall(r"RUN:(.*)", re.sub(r"\\\s*\n\s*//\s*RUN:", " ", text)):
        for command in re.findall(r"llvm-tblgen([^|&]*)", line):
            command = command.replace("%p", os.path.dirname(path)).replace("%S", os.path.dirname(path))
            command = re.sub(r"\d?>\s*\S+", "", command).replace("%s", "")
            options = []
            words = shlex.split(command)
            for index, word in enumerate(words):
                if word in ("-I", "-D"):
                    options += [word, words[index + 1]]
                elif word.startswith(("-I", "-D")) or word.endswith("no-warn-on-unused-template-args"):
                    options.append(word)
            if options not in result:
                result.append(options)
    return result or [["-I", os.path.dirname(path)]]


def run(program, arguments):
    try:
        result = subprocess.run([program] + arguments, capture_output=True, timeout=1800, stdin=subprocess.DEVNULL)
    except subprocess.TimeoutExpired:
        return ["timeout", "", ""]
    errors = result.stderr.replace(program.encode(), b"tblgen").replace(b"bltblgen:", b"tblgen:")
    # The end of this report is about upstream's memory.
    output = result.stdout.split(b"\n-------------------- Memory Allocation Stats")[0]
    return [result.returncode, hashlib.sha256(output).hexdigest(), errors.decode("latin1")]


def oracle(arguments, path):
    """What upstream does. Kept on disk, as neither the program nor its input ever changes."""
    key = " ".join(arguments).encode() + open(path, "rb").read()
    entry = CACHE / ("tablegen-" + hashlib.sha256(key).hexdigest())
    if entry.exists():
        return json.loads(entry.read_text())
    result = run(ORACLE, arguments)
    # Upstream ran out of time or was killed, which says nothing about the input.
    if result[0] not in (0, 1):
        return result
    CACHE.mkdir(parents=True, exist_ok=True)
    temporary = entry.with_suffix(".%d" % threading.get_native_id())
    temporary.write_text(json.dumps(result))
    temporary.replace(entry)
    return result


def compare(job):
    action, options, path = job
    arguments = action.split() + options + [path]
    ours, theirs = run(BLTBLGEN, arguments), oracle(arguments, path)
    if theirs[0] not in (0, 1):
        return "skipped"
    if ours[0] not in (0, 1):
        return "crash"
    if ours[0] != theirs[0]:
        return "status"
    if ours[1] != theirs[1]:
        return "diff"
    return "same" if ours[2] == theirs[2] else "message"


def groups_of(head):
    """The values of the lines at the start of the file, by keyword, for every group of files."""
    groups = []
    for line in head:
        keyword, _, value = line.partition(" ")
        if line.startswith("#"):
            continue
        if not groups or (keyword != "action" and groups[-1]["action"]):
            groups.append({"glob": [], "without": [], "action": []})
        groups[-1][keyword].append(value)
    return groups


def main():
    update = sys.argv[1] == "--update"
    expectation = pathlib.Path(sys.argv[-1])
    lines = expectation.read_text().splitlines()
    head = [line for line in lines if line.startswith(("#", "glob ", "without ", "action "))]
    jobs = []
    for group in groups_of(head):
        left_out = group["without"]
        paths = sorted({path for pattern in group["glob"] for path in glob.glob(LLVM + pattern, recursive=True)})
        paths = [path for path in paths if not any(text in open(path, encoding="latin1").read() for text in left_out)]
        if not paths:
            sys.exit("no input files; run scripts/setup.sh")
        jobs += [(action, options, path) for path in paths for options in options_of(path) for action in group["action"]]
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
        results = list(pool.map(compare, jobs))
    print(expectation.name, dict(collections.Counter(results)))
    listed = sorted({" ".join([result, action] + options + [path]).replace(LLVM, "")
                     for result, (action, options, path) in zip(results, jobs) if result != "same"})
    if update:
        expectation.write_text("\n".join(head + listed) + "\n")
        return
    expected = lines[len(head):]
    for line in sorted(set(listed) - set(expected)):
        print("new:", line)
    for line in sorted(set(expected) - set(listed)):
        print("gone:", line)
    if set(listed) != set(expected):
        sys.exit(1)


main()
