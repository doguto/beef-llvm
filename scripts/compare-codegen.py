#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Checks the code bllc generates against upstream's llc.

usage: compare-codegen.py [--bllc=<option>]... <mode> <arguments>, where the options are for bllc only
       compare-codegen.py programs <.ll file>...
       compare-codegen.py random <first seed> <count>
       compare-codegen.py compile [--update] <expectation file>

programs  compiles each program with both, once through assembly and once to an object file, and compares what they print.
random    compiles the two halves of random programs (see random-ir.py) separately, and links all four combinations.
compile   compiles many files. The expectation file has the format of compare-ir.py; the results are:
  unsupported  bllc names something it does not support yet
  reject       bllc reports another error
  crash        bllc ended in another way
"""
import collections
import concurrent.futures
import glob
import os
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
TOOLCHAIN = pathlib.Path(os.environ.get("BEEF_LLVM_TOOLCHAIN", ROOT / ".toolchain"))
ORACLE = TOOLCHAIN / "llvm/bin"
BLLC = os.environ.get("BLLC", str(ROOT / "build/Release_Linux64/bllc/bllc"))
TESTS = str(TOOLCHAIN / "llvm-project/llvm/test") + "/"
LLC = [ORACLE / "llc", "-relocation-model=pic", "-filetype=obj"]
# From the command line.
OPTIONS = []
# Object files of 4 GiB and more.
TOO_LARGE = ("CodeGen/X86/big-array-init.ll", "CodeGen/X86/global-with-max-align.ll")


class Failure(Exception):
    pass


def run(*command):
    result = subprocess.run(command, capture_output=True, timeout=300)
    if result.returncode != 0:
        raise Failure("%s: %s" % (pathlib.Path(command[0]).name, result.stderr.decode("latin1").strip()[-300:]))


def execute(directory, name, *objects):
    program = "%s/%s" % (directory, name)
    run("c++", *objects, "-o", program)
    result = subprocess.run([program], capture_output=True, timeout=300)
    return result.returncode, result.stdout


def check_program(path):
    with tempfile.TemporaryDirectory() as directory:
        base = directory + "/"
        try:
            run(*LLC, path, "-o", base + "llc.o")
            run(BLLC, *OPTIONS, "-relocation-model=pic", "-filetype=obj", path, "-o", base + "object.o")
            run(BLLC, *OPTIONS, "-relocation-model=pic", path, "-o", base + "text.s")
            run(ORACLE / "llvm-mc", "-filetype=obj", "-triple=x86_64-linux-gnu", base + "text.s", "-o", base + "text.o")
            expected = execute(directory, "llc", base + "llc.o")
            for kind in ("object", "text"):
                if execute(directory, kind, base + kind + ".o") != expected:
                    return "%s: the output of the program differs (%s)" % (path, kind)
        except (Failure, subprocess.TimeoutExpired) as error:
            return "%s: %s" % (path, error)


def check_random(seed):
    with tempfile.TemporaryDirectory() as directory:
        base = directory + "/"
        try:
            for part in ("main", "functions"):
                source = subprocess.run([sys.executable, ROOT / "scripts/random-ir.py", str(seed), part], capture_output=True, check=True)
                pathlib.Path(base + part + ".ll").write_bytes(source.stdout)
                run(*LLC, base + part + ".ll", "-o", base + part + ".llc.o")
                run(BLLC, *OPTIONS, "-relocation-model=pic", "-filetype=obj", base + part + ".ll", "-o", base + part + ".bllc.o")
            expected = None
            for main, functions in (("llc", "llc"), ("bllc", "llc"), ("llc", "bllc"), ("bllc", "bllc")):
                result = execute(directory, "program", "%smain.%s.o" % (base, main), "%sfunctions.%s.o" % (base, functions))
                expected = expected or result
                if result != expected:
                    return "seed %d: the output differs with main from %s and functions from %s" % (seed, main, functions)
        except (Failure, subprocess.TimeoutExpired) as error:
            return "seed %d: %s" % (seed, error)


def compile_file(path):
    try:
        result = subprocess.run([BLLC, *OPTIONS, "-relocation-model=pic", "-filetype=obj", path, "-o", "/dev/null"], capture_output=True, timeout=300)
    except subprocess.TimeoutExpired:
        return "crash"
    if result.returncode == 0:
        return "ok"
    error = result.stderr.decode("latin1")
    if result.returncode != 1 or "FATAL" in error:
        return "crash"
    return "unsupported" if "not supported yet" in error else "reject"


def map_all(function, items):
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as executor:
        return list(executor.map(function, items))


def check_list(update, expectation):
    lines = expectation.read_text().splitlines()
    patterns = [line for line in lines if line.startswith("glob ")]
    expected = {line for line in lines if line and not line.startswith("glob ")}
    files = sorted({file for pattern in patterns for file in glob.glob(TESTS + pattern[5:], recursive=True) if not file.endswith(TOO_LARGE)})
    assert files
    results = map_all(compile_file, files)
    actual = {"%s %s" % (result, file[len(TESTS):]) for result, file in zip(results, files) if result != "ok"}
    print(expectation.name, dict(collections.Counter(results)))
    if update:
        expectation.write_text("\n".join(patterns + sorted(actual)) + "\n")
        return []
    return ["no longer: " + line for line in sorted(expected - actual)] + ["unexpected: " + line for line in sorted(actual - expected)]


def main():
    while sys.argv[1].startswith("--bllc="):
        OPTIONS.append(sys.argv.pop(1)[len("--bllc="):])
    mode, arguments = sys.argv[1], sys.argv[2:]
    if mode == "compile":
        problems = check_list(arguments[0] == "--update", pathlib.Path(arguments[-1]))
    else:
        items = arguments if mode == "programs" else range(int(arguments[0]), int(arguments[0]) + int(arguments[1]))
        assert items
        problems = [problem for problem in map_all(check_program if mode == "programs" else check_random, items) if problem]
        print("%s: %d of %d agree" % (mode, len(items) - len(problems), len(items)))
    print("\n".join(problems[:200]), end="\n" if problems else "")
    return int(bool(problems))


if __name__ == "__main__":
    sys.exit(main())
