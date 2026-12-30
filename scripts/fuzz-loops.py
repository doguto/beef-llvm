#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Runs pass pipelines with bllc and with upstream's opt on random nests of loops and compares the results.

usage: fuzz-loops.py [--keep <directory>] <first seed> <last seed> <pipeline>...

Each seed stands for one module. Its loops count up or down with several steps, limits and flags, test at the top or at the
bottom, may have further exits, and access arrays. --keep writes the modules with other results to a directory.
"""
import collections
import concurrent.futures
import importlib.util
import os
import pathlib
import random
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("compare_ir", ROOT / "scripts/compare-ir.py")
ir = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ir)

HEAD = '''target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
@g = global [64 x i32] zeroinitializer
declare void @use(i64)
declare i1 @cond()
'''


def width(type):
    return int(type[1:])


class Function:
    """Variables live in stack slots; mem2reg turns those into phi nodes later."""

    def __init__(self, rng, name):
        self.rng, self.name = rng, name
        self.counter = rng.choice(["i32", "i32", "i64", "i16", "i8"])
        self.type = rng.choice(["i32", "i64", "i8"])
        self.element = rng.choice(["i32", "i8", "i64", "i16"])
        self.must_progress = rng.random() < 0.5
        self.lines, self.values, self.blocks = [], 0, 0
        # The counters of the loops around the current place.
        self.counters = []

    def emit(self, line):
        self.lines.append("  " + line)

    def define(self, text):
        self.values += 1
        self.emit("%%t%d = %s" % (self.values, text))
        return "%%t%d" % self.values

    def block(self):
        self.blocks += 1
        return "b%d" % self.blocks

    def start(self, block):
        self.lines.append(block + ":")

    def cast(self, value, old, new):
        if old == new:
            return value
        operation = "trunc" if width(old) > width(new) else self.rng.choice(["sext", "zext"])
        return self.define("%s %s %s to %s" % (operation, old, value, new))

    def value(self):
        rng, choice = self.rng, self.rng.random()
        if choice < 0.35 and self.counters:
            return self.cast(rng.choice(self.counters), self.counter, self.type)
        if choice < 0.55:
            return str(rng.choice([0, 1, 2, 3, 4, 7, 8, 16, 100, -1, -2]))
        if choice < 0.7:
            return self.define("load %s, ptr %%s%d" % (self.type, rng.randrange(3)))
        if choice < 0.8:
            return self.cast(rng.choice(["%a", "%n"]), self.counter, self.type)
        operation = rng.choice("add add add sub mul and or xor shl lshr ashr udiv urem sdiv".split())
        a, b = self.value(), self.value()
        if operation in ("shl", "lshr", "ashr"):
            b = str(rng.randrange(width(self.type)))
        if operation in ("udiv", "urem", "sdiv"):
            b = str(rng.choice([1, 2, 3, 4, 7, 8, 10]))
        flags = rng.choice(["", "", " nsw", " nuw", " nuw nsw"]) if operation in ("add", "sub", "mul", "shl") else ""
        return self.define("%s%s %s %s, %s" % (operation, flags, self.type, a, b))

    def condition(self, predicates):
        return self.define("icmp %s %s %s, %s" % (self.rng.choice(predicates.split()), self.type, self.value(), self.value()))

    def address(self, base=None):
        rng = self.rng
        index = str(rng.randrange(4))
        if self.counters and rng.random() < 0.85:
            index = self.cast(rng.choice(self.counters[-2:]), self.counter, "i64")
            choice = rng.random()
            if choice < 0.2:
                index = self.define("add nsw i64 %s, %d" % (index, rng.choice([1, -1, 2, 4])))
            elif choice < 0.3:
                index = self.define("sub nsw i64 %%m, %s" % index)
            elif choice < 0.4:
                index = self.define("mul nsw i64 %s, %d" % (index, rng.choice([2, 3, 4])))
        return self.define("getelementptr inbounds %s, ptr %s, i64 %s" % (
            rng.choice([self.element] * 5 + ["i8"]), base or rng.choice(["%p", "%q", "@g"]), index))

    def statement(self, depth):
        rng, choice = self.rng, self.rng.random()
        if choice < 0.3:
            self.emit("store %s %s, ptr %%s%d" % (self.type, self.value(), rng.randrange(3)))
        elif choice < 0.5:
            value = rng.choice(["0", "0", "-1", "5", None]) or self.cast(self.value(), self.type, self.element)
            self.emit("store %s %s, ptr %s" % (self.element, value, self.address()))
        elif choice < 0.6:
            value = self.define("load %s, ptr %s" % (self.element, self.address("%q")))
            self.emit("store %s %s, ptr %s" % (self.element, value, self.address("%p")))
        elif choice < 0.67:
            self.emit("call void @use(i64 %s)" % self.cast(self.value(), self.type, "i64"))
        elif choice < 0.8:
            inner, after = self.block(), self.block()
            self.emit("br i1 %s, label %%%s, label %%%s" % (self.condition("eq ne slt sgt ult uge"), inner, after))
            self.start(inner)
            self.statement(depth)
            self.emit("br label %" + after)
            self.start(after)
        elif depth < 3:
            self.loop(depth + 1)

    def loop(self, depth):
        rng, type, slot = self.rng, self.counter, "%%i%d" % depth
        tests_first = rng.random() < 0.6
        step = rng.choice([1, 1, 1, 1, 2, 3, -1, 4])
        first = rng.choice(["0", "0", "0", "1", "%a"])
        limit = rng.choice(["%n", "%n", "%a", str(rng.choice([1, 2, 3, 4, 5, 8, 10, 17, 32, 100]))])
        predicate = rng.choice("ne slt slt ult ult sle ule".split())
        if step < 0:
            first, limit, predicate = limit, rng.choice(["0", "0", "1"]), rng.choice("ne sgt ugt sge".split())
        header, body, latch, end = (self.block() for _ in range(4))
        self.emit("store %s %s, ptr %s" % (type, first, slot))
        self.emit("br label %" + (header if tests_first else body))
        if tests_first:
            self.start(header)
            count = self.define("load %s, ptr %s" % (type, slot))
            test = "call i1 @cond()" if rng.random() < 0.15 else "icmp %s %s %s, %s" % (predicate, type, count, limit)
            self.emit("br i1 %s, label %%%s, label %%%s" % (self.define(test), body, end))
        self.start(body)
        self.counters.append(self.define("load %s, ptr %s" % (type, slot)))
        for _ in range(rng.choice([1, 1, 2, 3])):
            self.statement(depth)
        if rng.random() < 0.2:
            after = self.block()
            self.emit("br i1 %s, label %%%s, label %%%s" % (self.condition("eq ugt slt"), end, after))
            self.start(after)
        self.counters.pop()
        self.emit("br label %" + latch)
        self.start(latch)
        count = self.define("load %s, ptr %s" % (type, slot))
        flags = rng.choice(["", " nsw", " nsw", " nuw nsw" if step > 0 else " nsw"])
        following = self.define("add%s %s %s, %d" % (flags, type, count, step))
        self.emit("store %s %s, ptr %s" % (type, following, slot))
        if tests_first:
            self.emit("br label %" + header)
        else:
            weights = ", !prof !{!\"branch_weights\", i32 %d, i32 %d}" % (rng.choice([1, 100]), rng.choice([1, 9])) if rng.random() < 0.1 else ""
            test = self.define("icmp %s %s %s, %s" % (predicate, type, rng.choice([following, following, count]), limit))
            self.emit("br i1 %s, label %%%s, label %%%s%s" % (test, body, end, weights))
        self.start(end)

    def text(self):
        for _ in range(self.rng.choice([1, 1, 2])):
            self.loop(1)
        for i in range(3):
            self.emit("call void @use(i64 %s)" % self.cast(self.define("load %s, ptr %%s%d" % (self.type, i)), self.type, "i64"))
        slots = ["  %%i%d = alloca %s" % (i, self.counter) for i in (1, 2, 3)] + ["  %%s%d = alloca %s" % (i, self.type) for i in range(3)]
        slots += ["  store %s %d, ptr %%s%d" % (self.type, i, i) for i in range(3)]
        alias = self.rng.choice(["", " noalias", " noalias"])
        return "define void @%s(ptr%s %%p, ptr%s %%q, %s %%n, %s %%a, i64 %%m)%s {\nentry:\n%s\n  ret void\n}\n" % (
            self.name, alias, alias, self.counter, self.counter, " mustprogress" if self.must_progress else "", "\n".join(slots + self.lines))


def upstream(data, pipeline):
    return ir.run([ir.ORACLE / "opt", "-S", "-passes=" + pipeline, "-o", "-"], data)


def sort_entries(match):
    """Upstream orders the entries of some phi nodes by the addresses of blocks when it unrolls, so each run may differ."""
    return " ".join(sorted(re.findall(r"\[ .*? \]", match[0])))


def compare(seed, pipelines, keep):
    rng = random.Random(seed)
    code, module, messages = upstream((HEAD + "\n".join(Function(rng, "f%d" % i).text() for i in range(3))).encode(), "mem2reg")
    if code != 0:
        sys.exit("seed %d: %s" % (seed, messages))
    data = module.encode("latin1")
    results = []
    for pipeline in pipelines:
        def output(result):
            module = ir.normalize(result[1])
            if "unroll" in pipeline:
                module = re.sub(r"(?<= = phi ).*", sort_entries, module)
            # Printers write to the standard error.
            return module, result[2] if "print<" in pipeline else ""
        expected = upstream(data, pipeline)
        if expected[0] == 1:
            sys.exit(expected[2])
        # Upstream's verifier of scalar evolution finds errors of upstream now and then.
        if expected[0] != 0:
            continue
        ours = ir.run([ir.BLLC, "-emit-llvm", "-passes=" + pipeline], data)
        if ours[0] != 0:
            results.append((seed, "failed", pipeline, ours[2][:200].strip()))
        elif output(expected) != output(ours):
            check = ir.run([ir.ORACLE / "opt", "-passes=verify", "-disable-output"], ours[1].encode("latin1"))
            results.append((seed, "diff" if check[0] == 0 else "invalid", pipeline, ""))
    if results and keep:
        (pathlib.Path(keep) / ("%d.ll" % seed)).write_bytes(data)
    return results


def main():
    arguments = sys.argv[1:]
    keep = None
    if arguments[0] == "--keep":
        keep, arguments = arguments[1], arguments[2:]
        os.makedirs(keep, exist_ok=True)
    counts = collections.Counter()
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("JOBS", os.cpu_count()))) as pool:
        for results in pool.map(lambda seed: compare(seed, arguments[2:], keep), range(int(arguments[0]), int(arguments[1]) + 1)):
            counts[results[0][1] if results else "same"] += 1
            for result in results:
                print(*result, flush=True)
    print(dict(counts))
    sys.exit(set(counts) != {"same"})


main()
