#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Runs slp-vectorizer with bllc and with upstream's opt on random straight-line code, compares the results and runs them.

usage: fuzz-slp.py [--keep <directory>] [--run <n>] [--pipeline <text>] [--options "<options>"] <first seed> <last seed>

Each seed stands for one program. Its functions do nearly the same thing to several neighbouring elements of arrays: with other
orders of elements and operands, other operations in some lanes, missing operations, reductions, loops and vectors built from scalars.
Nothing in them is undefined, and floating point numbers stay small whole numbers, so the program prints the same
whatever is done to it. Programs with a result other than upstream's are always run, the others for every n-th seed (--run):
upstream's lli runs what the pass of bllc returns, and gcc links what bllc makes of it with its own code generator.
--keep writes the modules with other results to a directory.
"""
import argparse
import collections
import concurrent.futures
import importlib.util
import os
import pathlib
import random
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("compare_ir", ROOT / "scripts/compare-ir.py")
ir = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ir)

COUNT = 48
HEAD = '''target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
@format = private constant [7 x i8] c"%016lx\\00"
declare i32 @printf(ptr, ...)
declare i32 @putchar(i32)
'''
FEATURES = ["", "", '"target-cpu"="x86-64-v3"', '"target-cpu"="x86-64-v2"', '"target-cpu"="x86-64-v4"', '"target-cpu"="znver3"']
NARROW = {"i16": ["i8"], "i32": ["i8", "i16"], "i64": ["i8", "i16", "i32"], "float": ["i8", "i16"], "double": ["i8", "i16", "float"]}


def is_float(type):
    return type in ("float", "double")


def bits(type):
    return {"float": 32, "double": 64}.get(type) or int(type[1:])


class Function:
    def __init__(self, rng, name):
        self.rng, self.name = rng, name
        self.type = rng.choice("i8 i16 i32 i32 i32 i64 i64 float float double".split())
        self.lines, self.values, self.declarations = [], 0, set()
        self.lanes = rng.choice([2, 3, 4, 4, 4, 5, 6, 7, 8, 8, 12, 16])
        self.noise = rng.choice([0, 0, 0.05, 0.15])

    def emit(self, line):
        self.lines.append("  " + line)

    def define(self, text):
        self.values += 1
        self.emit("%%t%d = %s" % (self.values, text))
        return "%%t%d" % self.values

    def constant(self, type, lane=0):
        number = self.rng.choice([0, 1, 1, 2, 3, 5, 7, lane, lane + 1, -1])
        return "%d.0" % number if is_float(type) else str(number)

    def load(self, type, array, index):
        place = self.define("getelementptr inbounds %s, ptr %s, i64 %d" % (type, array, index % COUNT))
        return self.define("load %s, ptr %s, align %d" % (type, place, self.rng.choice([bits(type) // 8] * 3 + [1])))

    def order(self):
        """Which element each lane takes."""
        rng, count = self.rng, self.lanes
        kind = rng.choice("same same same reverse shuffled repeated stride splat pairs".split())
        order = list(range(count))
        if kind == "reverse":
            order.reverse()
        elif kind == "shuffled":
            rng.shuffle(order)
        elif kind == "repeated":
            order = [rng.randrange(count) for _ in order]
        elif kind == "stride":
            order = [i * rng.choice([2, 2, 3]) for i in order]
        elif kind == "splat":
            order = [0] * count
        elif kind == "pairs":
            order = [i ^ 1 for i in order]
        return order

    def leaf(self, type):
        """Gives a function of the lane."""
        rng, choice = self.rng, self.rng.random()
        array, base, order = rng.choice(["%p", "%p", "%q", "%r"]), rng.randrange(16), self.order()
        if choice < 0.6:
            seen = {}
            reuse = rng.random() < 0.7
            def value(lane):
                if not reuse or order[lane] not in seen:
                    seen[order[lane]] = self.load(type, array, base + order[lane])
                return seen[order[lane]]
            return value
        if choice < 0.7:
            same = rng.choice([self.constant(type), None])
            return lambda lane: same or self.constant(type, lane)
        if choice < 0.8:
            argument = "%x" if type == self.type else self.constant(type)
            return lambda lane: argument
        if choice < 0.9 and type in NARROW:
            return self.cast(rng.choice(NARROW[type]), type, 9)
        vector = self.define("load <%d x %s>, ptr %s, align 1" % (self.lanes, type, array))
        return lambda lane: self.define("extractelement <%d x %s> %s, i32 %d" % (self.lanes, type, vector, order[lane] % self.lanes))

    def cast(self, narrow, type, depth):
        inner = self.leaf(narrow) if depth > 2 else self.tree(narrow, depth + 1)
        operation = self.rng.choice(["sext", "zext"])
        if is_float(type):
            operation = "fpext" if is_float(narrow) else self.rng.choice(["sitofp", "uitofp"])
        return lambda lane: self.define("%s %s %s to %s" % (operation, narrow, inner(lane), type))

    def binary(self, type, operation, a, b, lane):
        if operation in ("smin", "smax", "umin", "umax"):
            self.declarations.add("declare %s @llvm.%s.%s(%s, %s)" % (type, operation, type, type, type))
            return self.define("call %s @llvm.%s.%s(%s %s, %s %s)" % (type, operation, type, type, a, type, b))
        if operation in ("minnum", "maxnum"):
            suffix = "f%d" % bits(type)
            self.declarations.add("declare %s @llvm.%s.%s(%s, %s)" % (type, operation, suffix, type, type))
            return self.define("call %s @llvm.%s.%s(%s %s, %s %s)" % (type, operation, suffix, type, a, type, b))
        if operation == "compare":
            test = self.define("fcmp olt %s %s, %s" % (type, a, b) if is_float(type) else "icmp slt %s %s, %s" % (type, a, b))
            return self.define("select i1 %s, %s %s, %s %s" % (test, type, a, type, b))
        return self.define("%s%s %s %s, %s" % (operation, self.flags if is_float(type) else "", type, a, b))

    def tree(self, type, depth=0):
        """A function that computes the value for a lane."""
        rng, choice = self.rng, self.rng.random()
        if depth > 3 or choice < 0.15 + 0.1 * depth:
            return self.leaf(type)
        if choice < 0.35 and type in NARROW:
            return self.cast(rng.choice(NARROW[type]), type, depth)
        if choice < 0.45 and not is_float(type) and bits(type) < 64:
            wide = rng.choice([t for t in ("i16", "i32", "i64") if bits(t) > bits(type)])
            inner = self.tree(wide, depth + 1)
            return lambda lane: self.define("trunc %s %s to %s" % (wide, inner(lane), type))
        if choice < 0.52 and not is_float(type):
            operation, inner = rng.choice(["shl", "lshr", "ashr"]), self.tree(type, depth + 1)
            amount = rng.choice([None, rng.randrange(bits(type))])
            return lambda lane: self.define("%s %s %s, %d" % (operation, type, inner(lane), rng.randrange(bits(type)) if amount is None else amount))
        names = "fadd fadd fsub minnum maxnum compare" if is_float(type) else "add add add sub mul and or xor smin umax compare"
        # Products of floating point numbers soon need more bits than there are.
        if is_float(type) and depth > 2:
            names += " fmul fmul"
        operation = rng.choice(names.split())
        other = rng.choice(names.split()) if rng.random() < 0.25 else operation
        pattern = rng.choice([lambda lane: lane % 2, lambda lane: lane >= self.lanes // 2, lambda lane: lane == 0, lambda lane: rng.randrange(2)])
        a, b = self.tree(type, depth + 1), self.tree(type, depth + 1)
        swapped = rng.choice([0, 0, 0.5])
        missing = self.noise
        def value(lane):
            first, second = a(lane), b(lane)
            if rng.random() < missing:
                return first
            chosen = other if pattern(lane) else operation
            if rng.random() < swapped and chosen not in ("sub", "fsub"):
                first, second = second, first
            return self.binary(type, chosen, first, second, lane)
        return value

    def statement(self):
        rng, type, choice = self.rng, self.type, self.rng.random()
        self.flags = rng.choice(["", " fast", " reassoc nsz", " contract"]) if is_float(type) else ""
        target = rng.choice(["%q", "%r"])
        value = self.tree(type)
        lanes = list(range(self.lanes))
        if rng.random() < 0.2:
            rng.shuffle(lanes)
        # Without this each lane is complete before the next one starts.
        results = {lane: value(lane) for lane in lanes}
        base = rng.randrange(16)
        def store(stored, index, kind=type):
            place = self.define("getelementptr inbounds %s, ptr %s, i64 %d" % (kind, target, index))
            self.emit("store %s %s, ptr %s, align %d" % (kind, stored, place, rng.choice([bits(kind) // 8] * 3 + [1])))
        if choice < 0.55:
            order = self.order() if rng.random() < 0.3 else range(self.lanes)
            for lane, place in zip(range(self.lanes), order):
                store(results[lane], base + place)
        elif choice < 0.85:
            if is_float(type):
                self.flags = rng.choice([" fast", " fast", " reassoc nsz", ""])
            operation = rng.choice((["fadd", "fadd", "minnum", "maxnum"] if is_float(type) else "add add add xor or and mul smin umax compare".split()))
            total = results[0] if rng.random() < 0.7 else "%x"
            queue = [results[lane] for lane in range(0 if total == "%x" else 1, self.lanes)]
            if rng.random() < 0.3:
                queue = [total] + queue
                while len(queue) > 1:
                    queue.append(self.binary(type, operation, queue.pop(0), queue.pop(0), 0))
                total = queue[0]
            else:
                for result in queue:
                    total = self.binary(type, operation, total, result, 0)
            store(total, base)
        elif choice < 0.95:
            vector = "poison"
            order = list(range(self.lanes))
            if rng.random() < 0.3:
                rng.shuffle(order)
            for lane in range(self.lanes):
                vector = self.define("insertelement <%d x %s> %s, %s %s, i32 %d" % (self.lanes, type, vector, type, results[lane], order[lane]))
            self.emit("store <%d x %s> %s, ptr %s, align 1" % (self.lanes, type, vector, target))
        elif not is_float(type):
            tests = [self.define("icmp %s %s %s, %s" % (rng.choice(["eq", "slt"]), type, results[lane], self.constant(type, lane))) for lane in range(self.lanes)]
            total = tests[0]
            for test in tests[1:]:
                total = self.define(rng.choice(["select i1 %s, i1 %s, i1 false", "and i1 %s, %s"]) % (total, test))
            store(self.define("select i1 %s, %s %s, %s 7" % (total, type, results[0], type)), base)
        # Something keeps a scalar alive.
        if rng.random() < 0.3:
            store(results[rng.randrange(self.lanes)], 40)

    def text(self, attributes):
        loops = self.rng.random() < 0.3
        for _ in range(self.rng.choice([1, 1, 2, 3])):
            self.statement()
        alias = self.rng.choice(["", " noalias", " noalias"])
        body = "\n".join(self.lines)
        if loops:
            body = '''  br label %%loop
loop:
  %%i = phi i32 [ 0, %%entry ], [ %%next, %%loop ]
%s
  %%next = add i32 %%i, 1
  %%more = icmp ult i32 %%next, 3
  br i1 %%more, label %%loop, label %%end
end:''' % body
        return "define void @%s(ptr%s %%p, ptr%s %%q, ptr%s %%r, %s %%x) %s {\nentry:\n%s\n  ret void\n}\n" % (
            self.name, alias, alias, alias, self.type, attributes, body)


def program(seed):
    rng = random.Random(seed)
    attributes = rng.choice(FEATURES)
    functions = [Function(rng, "f%d" % i) for i in range(2)]
    texts = [function.text("#0") for function in functions]
    parts, main = [HEAD], []
    for function in functions:
        type, name = function.type, function.name
        for array in "pqr":
            # Loads of narrower types read the same bytes. Of floating point numbers these are small as well.
            numbers = [rng.choice([rng.randrange(-4, 5), rng.randrange(-4, 5), rng.getrandbits(7)]) for _ in range(COUNT * 2)]
            values = ", ".join("%s %s" % (type, "%d.0" % number if is_float(type) else number) for number in numbers)
            parts.append("@%s.%s = global [%d x %s] [%s], align 16" % (name, array, COUNT * 2, type, values))
        main.append("  call void @%s(ptr @%s.p, ptr @%s.q, ptr @%s.r, %s %s)" % (name, name, name, name, type, "3.0" if is_float(type) else "3"))
        for array in "qr":
            main.append("  call void @show(ptr @%s.%s, i64 %d)" % (name, array, COUNT * 2 * bits(type) // 64))
    parts += sorted(set().union(*(function.declarations for function in functions))) + texts
    parts.append('''define void @show(ptr %%p, i64 %%n) {
entry:
  br label %%loop
loop:
  %%i = phi i64 [ 0, %%entry ], [ %%next, %%loop ]
  %%place = getelementptr i64, ptr %%p, i64 %%i
  %%value = load i64, ptr %%place, align 1
  call i32 (ptr, ...) @printf(ptr @format, i64 %%value)
  %%next = add i64 %%i, 1
  %%more = icmp ult i64 %%next, %%n
  br i1 %%more, label %%loop, label %%end
end:
  call i32 @putchar(i32 10)
  ret void
}
define i32 @main() {
%s
  ret i32 0
}
attributes #0 = { nounwind %s }
''' % ("\n".join(main), attributes))
    return "\n".join(parts).encode()


def interpret(module):
    return ir.run([ir.ORACLE / "lli", "-mcpu=native", "-"], module)


def compile_and_run(module):
    # The processor here may lack what is particular to this one.
    module = module.replace(b'"target-cpu"="znver3"', b'"target-cpu"="x86-64-v3"')
    with tempfile.TemporaryDirectory() as directory:
        result = ir.run([ir.BLLC, "-relocation-model=pic", "-filetype=obj", "-o", directory + "/a.o"], module)
        if result[0] != 0:
            return result
        subprocess.run(["gcc", directory + "/a.o", "-o", directory + "/a"], check=True)
        return ir.run([directory + "/a"], b"")


def compare(seed, arguments):
    data = program(seed)
    options = arguments.options.split()
    expected = ir.run([ir.ORACLE / "opt", "-S", "-passes=" + arguments.pipeline, *options, "-o", "-"], data)
    if expected[0] != 0:
        return [] if "PLEASE submit" in expected[2] else [(seed, "generator", expected[2][:300])]
    ours = ir.run([ir.BLLC, "-emit-llvm", "-passes=" + arguments.pipeline, *options], data)
    results = []
    if ours[0] != 0:
        results.append((seed, "failed", ours[2][:200].strip()))
    else:
        if ir.normalize(expected[1]) != ir.normalize(ours[1]):
            results.append((seed, "diff", ""))
        if results or (arguments.run and seed % arguments.run == 0):
            module = ours[1].encode("latin1")
            want = interpret(data)
            # The processor here need not have what the program asks for.
            if want[0] == 0 and interpret(expected[1].encode("latin1"))[:2] == want[:2]:
                for name, got in ("lli", interpret(module)), ("bllc", compile_and_run(module)):
                    if got[:2] != want[:2]:
                        results.insert(0, (seed, "WRONG", "%s %s" % (name, got[2][:200].strip())))
    if results and arguments.keep:
        (pathlib.Path(arguments.keep) / ("%d.ll" % seed)).write_bytes(data)
    return results


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--keep")
    parser.add_argument("--run", type=int, default=0)
    parser.add_argument("--pipeline", default="slp-vectorizer")
    parser.add_argument("--options", default="")
    parser.add_argument("first", type=int)
    parser.add_argument("last", type=int)
    arguments = parser.parse_args()
    if arguments.keep:
        os.makedirs(arguments.keep, exist_ok=True)
    counts = collections.Counter()
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("JOBS", os.cpu_count()))) as pool:
        for results in pool.map(lambda seed: compare(seed, arguments), range(arguments.first, arguments.last + 1)):
            counts[results[0][1] if results else "same"] += 1
            for result in results:
                print(*result, flush=True)
    print(dict(counts))
    sys.exit(set(counts) != {"same"})


main()
