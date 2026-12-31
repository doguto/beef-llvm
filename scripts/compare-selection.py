#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Compares the machine instructions that bllc selects with those of upstream's llc.

usage: compare-selection.py [--update] [--show] [--jobs=<n>] <expectation file>
       compare-selection.py [--jobs=<n>] random <first seed> <count>

A test is compiled with the options of the first of its RUN lines that is for x86-64 ELF, see compare-graphs.py. bllc gets
the LLVM IR that reaches upstream's instruction selector, so that no other pass matters. The machine IR right after selection
has to be the same. -O0 is left out, where upstream uses another selector. So it does for functions with optnone: bllc has to
select them, but the result is not compared, and they are counted apart.

The expectation file has lines "glob <pattern>", relative to llvm/test, maybe "every <n>" to take one of n files,
maybe "whole <options of llc>" to give bllc and llc the test itself with these options, so that the passes before selection matter, too,
maybe "passes <last pass for llc> <pass>,..." to go on with these machine passes after selection, and "<file> <same> of <functions>[, <reason>...]" for
each file with functions that are not the same. The check fails when the results differ in either direction; --update rewrites
the file. --show prints the differences. random compares what random-ir.py makes, see there.
"""
import collections
import concurrent.futures
import difflib
import glob
import importlib.util
import os
import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("compare_graphs", ROOT / "scripts/compare-graphs.py")
graphs = importlib.util.module_from_spec(spec)
spec.loader.exec_module(graphs)


def split(text):
    """The machine functions by name."""
    documents = [document for document in re.split(r"(?m)^---.*\n", text) if document.startswith("name:")]
    return {re.match(r"name: +(.*)", document)[1]: document.replace("\n...\n", "\n") for document in documents}


def upstream(path, options, extra=(), last="x86-isel"):
    """The LLVM IR before selection and the machine functions after it, or None."""
    try:
        result = subprocess.run([graphs.LLC, "-stop-after=" + last, "-simplify-mir", *options, *extra, path, "-o", "-"], capture_output=True, timeout=120)
    except subprocess.TimeoutExpired:
        return None
    text = result.stdout.decode("latin1")
    if result.returncode != 0 or not text.startswith("--- |\n"):
        return None
    module, _, functions = text[6:].partition("\n...\n")
    return re.sub("(?m)^  ", "", module) + "\n", split(functions)


def without_optimization(module):
    """The names of the functions with the attribute optnone."""
    groups = {number for number, attributes in re.findall(r"(?m)^attributes (#\d+) = \{(.*)\}", module) if re.search(r"\boptnone\b", attributes)}
    found = re.findall(r'(?m)^define [^@]*@("[^"]*"|[^\s(]+)\(.*\) .*?(#\d+)', module)
    # MIR has no name for a function that has only a number.
    return {"" if name.isdigit() else name.strip('"') for name, group in found if group in groups}


def normalize(text):
    # Upstream prints the address of metadata without a number, and does not name labels as long as it writes no assembler text.
    return re.sub("<0x[0-9a-f]+>", "<badref>", re.sub(r"<mcsymbol \.Ltmp\d+>", "<mcsymbol >", text))


def compare(path, options, show, whole=None, passes=None):
    """How many functions there are to compare, how many are the same, what is wrong with the others, and how many are not compared."""
    expected = upstream(path, options, whole or (), *(passes[:1] if passes else ()))
    if expected is None:
        return None
    module, functions = expected
    reasons, same, first = collections.Counter(), 0, 0
    optnone, left_out = without_optimization(module), 0
    with tempfile.NamedTemporaryFile(suffix=".ll") as file:
        file.write(module.encode("latin1") if whole is None else pathlib.Path(path).read_bytes())
        file.flush()
        names = list(functions)
        while first < len(names):
            try:
                result = subprocess.run([graphs.BLLC, "-isel-mir", *([] if whole is not None else ["-isel-prepared"]), *(["-isel-passes=" + passes[1]] if passes else []), "-isel-first=%d" % first, *options, *(whole or ()), file.name], capture_output=True, timeout=120)
            except subprocess.TimeoutExpired:
                reasons["timeout"] += 1
                break
            ours = split(result.stdout.decode("latin1"))
            for name, text in ours.items():
                if name.strip("'\"") in optnone:
                    left_out += 1
                    continue
                want, got = normalize(functions.get(name, "")), normalize(text)
                if want == got:
                    same += 1
                    continue
                reasons["diff"] += 1
                if show:
                    print("\n".join(["=== %s %s %s" % (path, " ".join(options), name)] + list(difflib.unified_diff(want.split("\n"), got.split("\n"), "upstream", "bllc", lineterm="", n=2))))
            first += len(ours)
            if result.returncode == 0:
                break
            message = next(iter(result.stderr.decode("latin1").splitlines()), "signal")
            if show:
                print("=== %s %s %s: %s" % (path, " ".join(options), names[first] if first < len(names) else "", message), flush=True)
            if result.returncode != 1 or "FATAL" in message:
                reasons["crash"] += 1
            else:
                # Registers and numbers of nodes are not part of the reason.
                message = re.sub(r"^(LLVM ERROR: |bllc: )?(\S*\.ll:[\d:]* )?| in the function '.*'| at line .*", "", message)
                lowering = re.match(r"(custom lowering of|cannot select:?) '?t\d+: [^=]*= ([\w:]+)", message)
                reasons[" ".join(lowering.groups()) if lowering else re.sub(r"\bt?\d+\b", "N", message)[:80]] += 1
            first += 1
    return len(names) - left_out, same, reasons, left_out


def compare_random(seed, show):
    source = subprocess.run([sys.executable, ROOT / "scripts/random-ir.py", str(seed), "all"], capture_output=True, check=True)
    with tempfile.NamedTemporaryFile(suffix=".ll", prefix="seed%d-" % seed) as file:
        file.write(source.stdout)
        file.flush()
        return compare(file.name, [], show)


def main():
    arguments = sys.argv[1:]
    show = "--show" in arguments
    jobs = next((int(argument[7:]) for argument in arguments if argument.startswith("--jobs=")), os.cpu_count())
    expected, header = [], []
    with concurrent.futures.ThreadPoolExecutor(jobs) as executor:
        if "random" in arguments:
            first, count = map(int, arguments[-2:])
            files = ["seed %d" % seed for seed in range(first, first + count)]
            results = list(executor.map(lambda seed: compare_random(seed, show), range(first, first + count)))
        else:
            expectation = pathlib.Path(arguments[-1])
            for line in expectation.read_text().splitlines():
                (header if line.startswith(("glob ", "every ", "whole", "passes ")) else expected).append(line)
            files = sorted(file for line in header if line.startswith("glob ") for file in glob.glob(graphs.TESTS + line[5:], recursive=True))
            files = [file for file in files if "-O0" not in (graphs.options_of(file) or ["-O0"])]
            files = files[::next((int(line[6:]) for line in header if line.startswith("every ")), 1)]
            passes = next((line.split()[1:] for line in header if line.startswith("passes ")), None)
            whole = next((line.split()[1:] for line in header if line.startswith("whole")), None)
            results = list(executor.map(lambda file: compare(file, graphs.options_of(file), show, whole, passes), files))
    assert files
    actual, total, reasons = [], collections.Counter(), collections.Counter()
    for file, result in zip(files, results):
        if result is None:
            total["skipped files"] += 1
            continue
        count, same, wrong, left_out = result
        total["optnone"] += left_out
        total["functions"] += count
        total["same"] += same
        reasons.update(wrong)
        if same != count:
            actual.append(", ".join(["%s %d of %d" % (file.replace(graphs.TESTS, ""), same, count)] + ["%d %s" % (number, reason) for reason, number in sorted(wrong.items())]))
    print("selection:", dict(total), dict(reasons.most_common(12)))
    if "random" in arguments:
        return int(total["same"] != total["functions"])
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
