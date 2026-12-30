#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Runs pass pipelines with bllc and with upstream's opt on random functions and compares the results.

usage: fuzz-passes.py [--keep <directory>] <seeds> <pipeline>...    seeds: <number> or <first>-<last>, separated by commas

Each seed stands for one module whose functions have random control flow: branches and switches, sometimes with branch weights,
undefined values, invokes or blocks that share code. --keep writes the modules with other results to a directory.
"""
import collections
import concurrent.futures
import importlib.util
import os
import pathlib
import random
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("compare_ir", ROOT / "scripts/compare-ir.py")
ir = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ir)

PREDICATES = "eq ne eq ne ult ugt slt sgt ule uge sle sge".split()
X86 = '''target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
'''
DECLARATIONS = '''@g = global i64 0
@h = global i64 0
declare i32 @personality(...)
declare void @effect()
attributes #0 = { nounwind willreturn memory(none) }
attributes #1 = { nounwind }
'''


class Function:
    """Values live in stack slots between blocks; mem2reg turns those into phi nodes later."""
    SLOTS = ["%v0", "%v1", "%v2"]

    def __init__(self, rng, name):
        self.rng, self.name = rng, name
        self.type = rng.choice(["i32", "i32", "i8", "i64", "i16"])
        self.width = int(self.type[1:])
        self.has_weights = rng.random() < 0.25
        self.has_undef = rng.random() < 0.2
        self.has_invokes = rng.random() < 0.2
        self.shares_code = rng.random() < 0.3
        self.back_edges = 0.05 if rng.random() < 0.8 else 0.25
        self.lines, self.count = [], 0

    def emit(self, line):
        self.lines.append("  " + line)

    def define(self, text):
        self.count += 1
        self.emit("%%t%d = %s" % (self.count, text))
        return "%%t%d" % self.count

    def constant(self):
        rng = self.rng
        if self.has_undef and rng.random() < 0.1:
            return rng.choice(["undef", "poison"])
        if rng.random() < 0.8:
            return str(rng.choice([0, 1, 2, 3, 4, 5, 7, 8, 16, -1, 10, 42]))
        return str(rng.randint(-2 ** (self.width - 1), 2 ** (self.width - 1) - 1))

    def compare(self, values):
        other = self.rng.choice(values) if self.rng.random() < 0.2 else self.constant()
        return self.define("icmp %s %s %s, %s" % (self.rng.choice(PREDICATES), self.type, self.rng.choice(values), other))

    def body(self, count, values):
        rng, type = self.rng, self.type
        for _ in range(count):
            kind, a = rng.random(), rng.choice(values)
            b = rng.choice(values) if rng.random() < 0.5 else self.constant()
            if kind < 0.42:
                operation = rng.choice("add sub and or xor mul shl lshr".split() + (["sdiv", "urem"] if rng.random() < 0.3 else []))
                flags = rng.choice(["", "", " nsw", " nuw"]) if operation in ("add", "sub", "mul", "shl") else ""
                values.append(self.define("%s%s %s %s, %s" % (operation, flags, type, a, b)))
            elif kind < 0.55:
                self.emit("store %s %s, ptr %s" % (type, a, rng.choice(self.SLOTS)))
            elif kind < 0.67:
                self.emit("store %s %s, ptr %s" % (type, rng.choice([a, self.constant()]), rng.choice(["%p", "%q", "%p", "@g"])))
            elif kind < 0.75:
                values.append(self.define("load %s, ptr %s" % (type, rng.choice(["%p", "%q", "@g", "@h"]))))
            elif kind < 0.81:
                values.append(self.define("call %s @call.%s(%s %s)%s" % (type, type, type, a, rng.choice(["", " #0", " #1"]))))
            elif kind < 0.88:
                condition = self.compare(values)
                values.append(self.define("select i1 %s, %s %s, %s %s" % (condition, type, rng.choice(values), type, self.constant())))
            elif kind < 0.92:
                name = rng.choice(["umin", "smax"])
                values.append(self.define("call %s @llvm.%s.%s(%s %s, %s %s)" % (type, name, type, type, a, type, b)))
            elif kind < 0.95:
                address = self.define("select i1 %%c, ptr @g, ptr %s" % rng.choice(["%p", "@h"]))
                values.append(self.define("load %s, ptr %s" % (type, address)))
            else:
                self.emit("call void @effect()")

    def weights(self, count):
        if not self.has_weights or self.rng.random() < 0.3:
            return ""
        return ', !prof !{!"branch_weights", %s}' % ", ".join("i32 %d" % self.rng.choice([0, 1, 1, 5, 100, 2000, 2147483647]) for _ in range(count))

    def case_values(self):
        rng, count = self.rng, self.rng.randint(1, 9)
        if rng.random() < 0.2:
            values = [1 << i for i in range(min(count, self.width - 2))]
        elif rng.random() < 0.7:
            first, step = rng.choice([0, 0, 0, 1, -2, 5, 97]), rng.choice([1, 1, 1, 2, 4])
            values = [first + i * step for i in range(count)]
        else:
            values = rng.sample(range(60), count)
        return [value for value in values if value < 2 ** (self.width - 1)]

    def generate(self):
        rng, type = self.rng, self.type
        blocks = rng.randint(3, 12)
        self.lines.append("define %s @%s(%s %%a, %s %%b, i1 %%c, i1 %%d, ptr %%p, ptr %%q)%s {" %
                          (type, self.name, type, type, " personality ptr @personality" if self.has_invokes else ""))
        for slot in self.SLOTS:
            self.emit("%s = alloca %s" % (slot, type))
            self.emit("store %s %s, ptr %s" % (type, rng.choice(["%a", "%b", self.constant()]), slot))
        self.emit("br label %b0")
        pads = []
        for block in range(blocks):
            def target():
                if rng.random() < self.back_edges:
                    return "label %%b%d" % rng.randrange(blocks)
                return "label %%b%d" % min(blocks - 1, block + rng.choice([1, 1, 1, 2, 2, 3, 4]))
            self.lines.append("b%d:" % block)
            values = ["%a", "%b"]
            state = rng.getstate()
            if self.shares_code and rng.random() < 0.6:
                # The code depends on the function only, except for the names.
                rng.seed("%s %d" % (self.name, rng.randrange(2)))
            for slot in self.SLOTS:
                if rng.random() < 0.5:
                    values.append(self.define("load %s, ptr %s" % (type, slot)))
            self.body(rng.choice([0, 0, 0, 1, 1, 2, 3]), values)
            rng.setstate(state)
            rng.random()
            kind = rng.random()
            if block == blocks - 1 or kind < 0.08:
                self.emit("unreachable" if rng.random() < 0.1 else "ret %s %s" % (type, rng.choice(values + [self.constant()])))
            elif kind < 0.3:
                self.emit("br " + target())
            elif kind < 0.7:
                condition = rng.choice(["%c", "%d", None, None, None]) or self.compare(values)
                if rng.random() < 0.15:
                    condition = self.define("%s i1 %s, %s" % (rng.choice(["and", "or", "xor"]), condition, rng.choice(["%c", "true"])))
                self.emit("br i1 %s, %s, %s%s" % (condition, target(), target(), self.weights(2)))
            elif self.has_invokes and kind < 0.78:
                self.define("invoke %s @call.%s(%s %s) to label %%b%d unwind label %%pad%d" % (type, type, type, rng.choice(values), block + 1, block))
                pads.append((block, target()))
            else:
                cases = self.case_values()
                targets = [target() for _ in range(rng.randint(1, 3))]
                self.emit("switch %s %s, %s [%s]%s" % (type, rng.choice(values), target(), " ".join(
                    "%s %d, %s" % (type, value, rng.choice(targets)) for value in cases), self.weights(len(cases) + 1)))
        for block, target in pads:
            self.lines.append("pad%d:" % block)
            self.emit("%%l%d = landingpad { ptr, i32 } %s" % (block, rng.choice(["cleanup", "catch ptr null"])))
            if rng.random() < 0.4:
                self.emit("call void @effect()")
            self.emit("resume { ptr, i32 } %%l%d" % block if rng.random() < 0.6 else "br " + target)
        return "\n".join(self.lines + ["}", ""])


def generate(seed):
    rng = random.Random(seed)
    functions = [Function(rng, "f%d" % i) for i in range(6)]
    text = "\n".join(function.generate() for function in functions)
    for type in sorted({function.type for function in functions}):
        text += "declare %s @call.%s(%s)\n" % (type, type, type)
        for name in ("umin", "smax"):
            text += "declare %s @llvm.%s.%s(%s, %s)\n" % (type, name, type, type, type)
    return rng.choice(["", X86]) + DECLARATIONS + text


def compare(seed, pipelines, keep):
    code, module, messages = ir.run([ir.ORACLE / "opt", "-S", "-passes=mem2reg", "-o", "-"], generate(seed).encode())
    if code != 0:
        sys.exit("seed %d: %s" % (seed, messages))
    data = module.encode("latin1")
    results = []
    for pipeline in pipelines:
        expected = ir.run([ir.ORACLE / "opt", "-S", "-passes=" + pipeline, "-o", "-"], data)
        if expected[0] != 0:
            continue
        ours = ir.run([ir.BLLC, "-emit-llvm", "-passes=" + pipeline], data)
        if ours[0] != 0:
            results.append((seed, "failed", pipeline, ours[2][:200]))
        elif ir.normalize(expected[1]) != ir.normalize(ours[1]):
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
    seeds = []
    for part in arguments[0].split(","):
        first, _, last = part.partition("-")
        seeds += range(int(first), int(last or first) + 1)
    counts = collections.Counter()
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("JOBS", os.cpu_count()))) as pool:
        for results in pool.map(lambda seed: compare(seed, arguments[1:], keep), seeds):
            counts[results[0][1] if results else "same"] += 1
            for result in results:
                print(*result, flush=True)
    print(dict(counts))
    sys.exit(set(counts) != {"same"})


main()
