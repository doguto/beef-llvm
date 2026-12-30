#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Feeds damaged bitcode to bllc, which has to report an error or read it, not to crash, hang or eat the memory.

usage: fuzz-bc.py <count> <seed> [directory for the inputs that fail] [glob, relative to llvm/test]
"""
import concurrent.futures
import glob
import importlib.util
import os
import pathlib
import random
import resource
import sys

sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("compare_bc", pathlib.Path(__file__).with_name("compare-bc.py"))
bc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(bc)

SECONDS = 20
MEMORY = 4 << 30


def damage(rand, data):
    data = bytearray(data)
    kind = rand.randrange(8)
    if kind == 0:
        return bytes(data[:rand.randrange(4, len(data))])
    if kind == 1:
        position = rand.randrange(4, len(data) - 4)
        data[position:position + 4] = rand.choice([b"\0" * 4, b"\xff" * 4, rand.randbytes(4)])
        return bytes(data)
    if kind == 2:
        position, size = rand.randrange(4, len(data)) & ~3, rand.randrange(4, 64, 4)
        del data[position:position + size]
        return bytes(data)
    for _ in range(rand.choice([1, 1, 1, 2, 4])):
        bit = rand.randrange(32, len(data) * 8)
        data[bit // 8] ^= 1 << bit % 8
    return bytes(data)


def limit():
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))


def run(data, arguments):
    code, _, error = bc.run([bc.ir.BLLC, *arguments, "-o", "/dev/null"], data, SECONDS, limit)
    return code, error


def main():
    count, seed = int(sys.argv[1]), int(sys.argv[2])
    directory = pathlib.Path(sys.argv[3]) if len(sys.argv) > 3 else None
    pattern = sys.argv[4] if len(sys.argv) > 4 else "Assembler/*.ll"
    rand = random.Random(seed)
    files = sorted(glob.glob(bc.ir.TESTS + pattern, recursive=True))
    inputs = [bitcode for file in files if (bitcode := next(bc.assemble(pathlib.Path(file).read_bytes()), None))]
    cases = [damage(rand, rand.choice(inputs)) for _ in range(count)]
    # Writing the module again visits everything that was read.
    arguments = [["-emit-llvm"], ["-emit-bc"]]
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as executor:
        results = list(executor.map(lambda case: run(case[1], arguments[case[0] % 2]), enumerate(cases)))
    failures = [(index, *result) for index, result in enumerate(results) if result[0] not in (0, 1) or (result[0] == 1 and "bllc: " not in result[1] and "Broken module" not in result[1])]
    print("%d damaged files: %d rejected, %d read, %d failures" % (
        count, sum(code == 1 for code, _ in results), sum(code == 0 for code, _ in results), len(failures)))
    for index, code, error in failures[:200]:
        print("case %d (%s): exit %s %s" % (index, arguments[index % 2][0], code, error[:200].splitlines()[:1]))
        if directory:
            directory.mkdir(parents=True, exist_ok=True)
            (directory / ("%d.bc" % index)).write_bytes(cases[index])
    return int(bool(failures))


if __name__ == "__main__":
    sys.exit(main())
