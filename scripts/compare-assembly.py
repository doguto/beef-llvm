#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Compares the assembly, or with "flags -filetype=obj" the objects, that bllc writes with those of upstream's llc.

usage: compare-assembly.py [--update] [--show] [--jobs=<n>] <expectation file>

A test is compiled with the options of the first of its RUN lines that is for x86-64 ELF, see compare-graphs.py.

The expectation file has lines "glob <pattern>", relative to llvm/test, maybe "every <n>" to take one of n files, maybe
"flags <options for both>", "options <options in place of those of the RUN line, for all files>", "llc <options of llc>" and
"runs <triple>", which takes all RUN lines with their options for llc, but with this triple, and also with each of the options
after it, separated by commas. "runs windows" takes the RUN lines for Windows and UEFI as they are. Then "<result> <file>[: <reason>]", or with "runs" "<result> <file> <options>[: <reason>]", for each
that is not the same:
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
    """Ends compilations with more than 256 MB of output or 8 GB of memory. What upstream does not compile is left out."""
    resource.setrlimit(resource.RLIMIT_FSIZE, (1 << 28, 1 << 28))
    resource.setrlimit(resource.RLIMIT_AS, (1 << 33, 1 << 33))


def runs_of(path, triple, variants):
    """The options of all RUN lines with llc, without those that only check something, print something or stop early."""
    text = re.sub(r"\\\n;\s*RUN:", "", pathlib.Path(path).read_text("latin1"))
    result = []
    for command in (command for line in re.findall(r"RUN:(.*)", text) for command in line.split("|")):
        match = re.match(r"\s*(?:not )?(?:--crash )?llc\b(.*)", command)
        if not match:
            continue
        words = re.sub(r"2>&1|\d?[<>]\s*\S+", "", match[1]).split()
        options, position = ["-mtriple=" + triple], 0
        if triple == "windows":
            own = re.search(r"-mtriple[= ]\s*(\S*(?:win|cyg|uefi)\S*)", match[1])
            if not own or "darwin" in own[1]:
                continue
            options = ["-mtriple=" + own[1]]
        while position < len(words):
            word = re.sub("^--", "-", words[position])
            position += 1
            if word == "-split-dwarf-file" and position < len(words):
                word += "=" + words[position]
                position += 1
            if re.fullmatch("-(o|mtriple|march|filetype|stop-after|stop-before)", word):
                position += 1
            elif word in ("-mcpu", "-mattr") and position < len(words):
                options.append(word + "=" + words[position])
                position += 1
            elif word.startswith("-") and not re.match(r"-($|mtriple|march|filetype|stop-|verify|debug$|debug-(only|pass|counter)|split-dwarf-output|print-|stats|pass-remarks|early-live|fast-isel-abort|fast-isel-report|x86-tile-ra|show-mc-encoding|asm-verbose)", word):
                options.append(word)
        for variant in [""] + variants:
            if options + variant.split() not in result:
                result.append(options + variant.split())
    return result


def compare(path, options, flags, llc, show):
    """The result and the reason, or None if there is nothing to compare."""
    if options is None:
        return None
    code, expected, _ = run(graphs.LLC, *options, *flags, *llc, path, "-o", "-")
    if code != 0:
        return None
    code, actual, errors = run(graphs.BLLC, *options, *flags, path, "-o", "-")
    title = "=== %s %s" % (path, " ".join(options))
    if code == 0:
        # Upstream lists the sections with calls for the import call optimization in an order that changes from run to run.
        if "win-import-call-optimization" in path:
            for _ in range(20):
                if actual == expected:
                    break
                expected = run(graphs.LLC, *options, *flags, *llc, path, "-o", "-")[1]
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
        (header if line.startswith(("glob ", "every ", "options ", "flags ", "llc ", "runs ")) else expected).append(line)

    def value(name):
        return next((line.split()[1:] for line in header if line.startswith(name + " ")), [])

    files = sorted(file for line in header if line.startswith("glob ") for file in glob.glob(graphs.TESTS + line[5:], recursive=True))
    files = files[::int((value("every") or [1])[0])]
    assert files
    triple = value("runs")
    if triple:
        variants = [variant.strip() for variant in " ".join(triple[1:]).split(",") if variant.strip()]
        tasks = [(file, options) for file in files for options in runs_of(file, triple[0], variants)]
    else:
        tasks = [(file, value("options") or graphs.options_of(file)) for file in files]
    with concurrent.futures.ThreadPoolExecutor(jobs) as executor:
        results = list(executor.map(lambda task: compare(*task, value("flags"), value("llc"), show), tasks))
    total, reasons, actual = collections.Counter(), collections.Counter(), []
    for (file, options), result in zip(tasks, results):
        total[result[0] if result else "skipped"] += 1
        if result and result[0] != "same":
            name = file.replace(graphs.TESTS, "") + (" " + " ".join(options[triple[0] != "windows":]) if triple else "")
            actual.append("%s %s%s" % (result[0], name, ": " + result[1] if result[1] else ""))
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
