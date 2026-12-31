#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Compares the assembly, or with "flags -filetype=obj" the objects, that bllc writes with those of upstream's llc.

usage: compare-assembly.py [--update] [--show] [--jobs=<n>] <expectation file>

A test is compiled with the options of the first of its RUN lines that is for x86-64 ELF, see compare-graphs.py. -O0 is left
out, where upstream uses another selector.

The expectation file has lines "glob <pattern>", relative to llvm/test, maybe "every <n>" to take one of n files, maybe
"flags <options for both>" and "llc <options of llc>", and "<result> <file>[: <reason>]" for each file that is not the same:
  diff         the output differs
  unsupported  bllc names something that it does not support yet
  reject       bllc reports another error
  crash        bllc ended in another way
The check fails when the results differ in either direction; --update rewrites the file. --show prints the differences.
"""
import collections
import concurrent.futures
import difflib
import glob
import hashlib
import importlib.util
import os
import pathlib
import re
import resource
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("compare_graphs", ROOT / "scripts/compare-graphs.py")
graphs = importlib.util.module_from_spec(spec)
spec.loader.exec_module(graphs)


def run(*command):
    """The exit code, the output, or its hash for objects, which can be very large, and the error messages."""
    is_object = "-filetype=obj" in command
    with tempfile.TemporaryFile() as output:
        try:
            result = subprocess.run(command, stdout=output, stderr=subprocess.PIPE, timeout=300, preexec_fn=limit_files)
        except subprocess.TimeoutExpired:
            return -1, "", "timeout"
        output.seek(0)
        text = hashlib.file_digest(output, "sha256").hexdigest() if is_object else output.read().decode("latin1")
    return result.returncode, text, result.stderr.decode("latin1")


def limit_files():
    """Ends compilations with more than 256 MB of output. What upstream does not compile is left out."""
    resource.setrlimit(resource.RLIMIT_FSIZE, (1 << 28, 1 << 28))


def compare(path, options, flags, llc, show):
    """The result and the reason, or None if there is nothing to compare."""
    if options is None or "-O0" in options:
        return None
    code, expected, _ = run(graphs.LLC, *options, *flags, *llc, path, "-o", "-")
    if code != 0:
        return None
    code, actual, errors = run(graphs.BLLC, *options, *flags, path, "-o", "-")
    title = "=== %s %s" % (path, " ".join(options))
    if code == 0:
        if actual == expected:
            return "same", ""
        if show:
            print("\n".join([title] + list(difflib.unified_diff(expected.split("\n"), actual.split("\n"), "upstream", "bllc", lineterm="", n=2))), flush=True)
        return "diff", ""
    message = next((line for line in errors.splitlines() if not line.startswith("bllc: warning")), "signal")
    if show:
        print("%s: %s" % (title, message), flush=True)
    if code != 1 or "FATAL" in errors:
        return "crash", ""
    message = re.sub(r"^(LLVM ERROR: |bllc: (error: )?)?(\S*\.ll:[\d:]* )?| in the function '.*'|^'[^']*': ", "", message)
    message = re.sub(r"\bt?\d+\b", "N", re.sub(r"\S*\.ll:\d+:\d+: ", "", message))[:80]
    return "unsupported" if re.search("not (supported|ported) yet", message) else "reject", message


def main():
    arguments = sys.argv[1:]
    show = "--show" in arguments
    jobs = next((int(argument[7:]) for argument in arguments if argument.startswith("--jobs=")), os.cpu_count())
    expectation = pathlib.Path(arguments[-1])
    header, expected = [], []
    for line in expectation.read_text().splitlines():
        (header if line.startswith(("glob ", "every ", "flags ", "llc ")) else expected).append(line)

    def value(name):
        return next((line.split()[1:] for line in header if line.startswith(name + " ")), [])

    files = sorted(file for line in header if line.startswith("glob ") for file in glob.glob(graphs.TESTS + line[5:], recursive=True))
    files = files[::int((value("every") or [1])[0])]
    assert files
    with concurrent.futures.ThreadPoolExecutor(jobs) as executor:
        results = list(executor.map(lambda file: compare(file, graphs.options_of(file), value("flags"), value("llc"), show), files))
    total, reasons, actual = collections.Counter(), collections.Counter(), []
    for file, result in zip(files, results):
        total[result[0] if result else "skipped"] += 1
        if result and result[0] != "same":
            actual.append("%s %s%s" % (result[0], file.replace(graphs.TESTS, ""), ": " + result[1] if result[1] else ""))
            if result[1]:
                reasons[result[1]] += 1
    print(expectation.name, dict(total), dict(reasons.most_common(12)))
    actual.sort()
    if "--update" in arguments:
        expectation.write_text("\n".join(header + actual) + "\n")
        return 0
    for line in sorted(set(expected) - set(actual)):
        print("no longer:", line)
    for line in sorted(set(actual) - set(expected)):
        print("unexpected:", line)
    return int(actual != expected or not total["same"])


if __name__ == "__main__":
    sys.exit(main())
