#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Checks the loop vectorizer on random loops over arrays.

usage: fuzz-vectorizer.py [--keep <directory>] [--run] <first seed> <last seed>

Each seed stands for one program of four loops, a target CPU, hints and options. The loops have reductions, inductions, recurrences, conditions, strides, early
exits and calls. Without --run the module after loop-vectorize and after default<O3> has to be the same as upstream's. With --run both compile the program and
it has to print the same; programs without fast math are compared with the unoptimized program as well. --keep writes the programs that fail to a directory.
"""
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

INTEGERS = ["i8", "i16", "i32", "i64"]
CPUS = ["x86-64", "x86-64", "x86-64-v2", "x86-64-v3", "x86-64-v3", "haswell", "skylake", "skylake-avx512", "sapphirerapids", "znver4", "slm", "btver2"]
HEAD = """target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
@a = global [4096 x i8] zeroinitializer, align 64
@b = global [4096 x i8] zeroinitializer, align 64
@c = global [4096 x i8] zeroinitializer, align 64
@format = constant [6 x i8] c"%016lx"
declare i32 @printf(ptr, ...)
declare void @llvm.assume(i1)
"""
MAIN = """
define void @fill() {
entry:
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %next, %loop ]
  %seed = phi i32 [ 12345, %entry ], [ %mixed, %loop ]
  %product = mul i32 %seed, 1103515245
  %mixed = add i32 %product, 12345
  %high = lshr i32 %mixed, 16
  %byte = trunc i32 %high to i8
  %masked = and i8 %byte, FILLMASK
  %small = and i8 %byte, 7
  %pa = getelementptr [4096 x i8], ptr @a, i64 0, i64 %i
  %pb = getelementptr [4096 x i8], ptr @b, i64 0, i64 %i
  %pc = getelementptr [4096 x i8], ptr @c, i64 0, i64 %i
  store volatile i8 %masked, ptr %pa
  store volatile i8 %small, ptr %pb
  store volatile i8 %masked, ptr %pc
  %next = add i64 %i, 1
  %done = icmp eq i64 %next, 4096
  br i1 %done, label %end, label %loop
end:
  ret void
}
define void @show(i64 %first) {
entry:
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %next, %loop ]
  %sum = phi i64 [ %first, %entry ], [ %sum3, %loop ]
  %pa = getelementptr [512 x i64], ptr @a, i64 0, i64 %i
  %pb = getelementptr [512 x i64], ptr @b, i64 0, i64 %i
  %pc = getelementptr [512 x i64], ptr @c, i64 0, i64 %i
  %va = load volatile i64, ptr %pa
  %vb = load volatile i64, ptr %pb
  %vc = load volatile i64, ptr %pc
  %sum0 = mul i64 %sum, 6364136223846793005
  %sum1 = add i64 %sum0, %va
  %mul1 = mul i64 %sum1, 31
  %sum2 = add i64 %mul1, %vb
  %mul2 = mul i64 %sum2, 31
  %sum3 = add i64 %mul2, %vc
  %next = add i64 %i, 1
  %done = icmp eq i64 %next, 512
  br i1 %done, label %end, label %loop
end:
  %ignored = call i32 (ptr, ...) @printf(ptr @format, i64 %sum3)
  ret void
}
"""


def width(type):
    return {"float": 32, "double": 64}.get(type) or int(type[1:])


class Loop:
    """One function. Variables live in stack slots; mem2reg turns those into phi nodes later."""

    def __init__(self, rng, name, runs, fast):
        self.rng, self.name, self.runs, self.fast = rng, name, runs, fast
        self.type = rng.choice(INTEGERS + ["i32", "i32", "float", "double"])
        self.counter = rng.choice(["i64", "i64", "i32"])
        self.lines, self.values, self.blocks, self.slots = [], 0, 0, []
        self.index = None
        self.known = []
        self.intrinsics = set()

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

    def real(self, type=None):
        return (type or self.type) in ("float", "double")

    def call(self, name, type, *arguments):
        self.intrinsics.add("declare %s @llvm.%s.%s(%s)" % (type, name, {"float": "f32", "double": "f64"}.get(type, type), ", ".join([type if argument not in ("true", "false") else "i1 immarg" for argument in arguments])))
        flags = self.flags() if self.real(type) else ""
        return self.define("call%s %s @llvm.%s.%s(%s)" % (flags, type, name, {"float": "f32", "double": "f64"}.get(type, type),
                                                        ", ".join(("i1 " if argument in ("true", "false") else type + " ") + argument for argument in arguments)))

    def flags(self):
        return " fast" if self.fast else ""

    def cast(self, value, old, new):
        if old == new:
            return value
        if self.real(old) and self.real(new):
            return self.define("%s %s %s to %s" % ("fptrunc" if old == "double" else "fpext", old, value, new))
        if self.real(old):
            # Out of range would be poison.
            self.intrinsics.add("declare %s @llvm.fptosi.sat.%s.%s(%s)" % (new, new, "f32" if old == "float" else "f64", old))
            return self.define("call %s @llvm.fptosi.sat.%s.%s(%s %s)" % (new, new, "f32" if old == "float" else "f64", old, value))
        if self.real(new):
            return self.define("%s %s %s to %s" % (self.rng.choice(["sitofp", "uitofp"]), old, value, new))
        return self.define("%s %s %s to %s" % ("trunc" if width(old) > width(new) else self.rng.choice(["sext", "zext"]), old, value, new))

    def constant(self, type=None):
        if self.real(type):
            return self.rng.choice(["0.0", "1.0", "2.0", "-0.5", "3.0", "10.0"])
        return str(self.rng.choice([0, 1, 2, 3, 4, 5, 7, 8, 15, 16, 100, -1, -2]))

    def address(self, type, base):
        rng, choice = self.rng, self.rng.random()
        index = self.cast(self.index, self.counter, "i64") if self.counter != "i64" else self.index
        if choice < 0.1:
            index = str(rng.randrange(4))
        elif choice < 0.25:
            index = self.define("mul nsw i64 %s, %d" % (index, rng.choice([2, 2, 3, 4])))
            if rng.random() < 0.6:
                index = self.define("add nsw i64 %s, %d" % (index, rng.choice([1, 2, 3])))
        elif choice < 0.35:
            index = self.define("add nsw i64 %s, %d" % (index, rng.choice([1, -1, 2, 8])))
        elif choice < 0.42:
            index = self.define("sub nsw i64 70, %s" % index)
        return self.define("getelementptr inbounds %s, ptr %s, i64 %s" % (type, base, index))

    def load(self):
        type = self.type if self.rng.random() < 0.7 else self.rng.choice(INTEGERS)
        return self.cast(self.define("load %s, ptr %s" % (type, self.address(type, self.rng.choice(["%p", "%q", "%q", "%q"])))), type, self.type)

    def condition(self):
        a, b = self.value(2), self.value(2)
        if self.real():
            return self.define("fcmp%s %s %s %s, %s" % (self.flags(), self.rng.choice("oeq olt ogt une ule uge".split()), self.type, a, b))
        return self.define("icmp %s %s %s, %s" % (self.rng.choice("eq ne slt sgt ult uge sle".split()), self.type, a, b))

    def value(self, depth=0):
        rng, choice = self.rng, self.rng.random()
        if self.known and choice < 0.25:
            return rng.choice(self.known)
        if choice < 0.5 or depth > 3:
            value = self.load()
        elif choice < 0.56:
            value = self.cast(self.index, self.counter, self.type)
        elif choice < 0.62:
            return self.constant()
        elif choice < 0.66:
            return "%x"
        elif choice < 0.72:
            condition = self.condition()
            value = self.define("select i1 %s, %s %s, %s %s" % (condition, self.type, self.value(depth + 1), self.type, self.value(depth + 1)))
        elif self.real():
            if choice < 0.8:
                name = rng.choice("sqrt fabs fmuladd floor ceil trunc copysign minnum maxnum fma".split())
                count = {"fmuladd": 3, "fma": 3, "copysign": 2, "minnum": 2, "maxnum": 2}.get(name, 1)
                value = self.call(name, self.type, *[self.value(depth + 1) for _ in range(count)])
            elif choice < 0.83:
                value = self.define("fneg%s %s %s" % (self.flags(), self.type, self.value(depth + 1)))
            else:
                value = self.define("%s%s %s %s, %s" % (rng.choice("fadd fadd fsub fmul fmul fdiv".split()), self.flags(), self.type, self.value(depth + 1), self.value(depth + 1)))
        elif choice < 0.8:
            name = rng.choice("smin smax umin umax abs bswap ctpop uadd.sat ssub.sat fshl cttz".split())
            if name == "bswap" and self.type == "i8":
                name = "ctpop"
            arguments = [self.value(depth + 1) for _ in range({"abs": 1, "bswap": 1, "ctpop": 1, "fshl": 3, "cttz": 1}.get(name, 2))]
            value = self.call(name, self.type, *arguments, *(["false"] if name in ("abs", "cttz") else []))
        else:
            operation = rng.choice("add add add sub mul mul and or xor shl lshr ashr udiv urem sdiv srem".split())
            a, b = self.value(depth + 1), self.value(depth + 1)
            if operation in ("shl", "lshr", "ashr"):
                b = str(rng.randrange(width(self.type))) if rng.random() < 0.7 else self.define("and %s %s, %d" % (self.type, b, width(self.type) - 1))
            if operation in ("udiv", "urem", "sdiv", "srem"):
                b = str(rng.choice([1, 2, 3, 4, 7, 8, 10])) if rng.random() < 0.6 else self.define("or %s %s, 1" % (self.type, self.define("and %s %s, 15" % (self.type, b))))
            # The program must not compute poison if it runs.
            flags = rng.choice(["", "", "", " nsw", " nuw"]) if operation in ("add", "sub", "mul", "shl") and not self.runs else ""
            value = self.define("%s%s %s %s, %s" % (operation, flags, self.type, a, b))
        self.known.append(value)
        return value

    def slot(self, type, first):
        self.slots.append((type, first))
        return "%%s%d" % (len(self.slots) - 1)

    def reduction(self):
        """An update of a variable that only this statement uses in the loop"""
        rng = self.rng
        if rng.random() < 0.15:
            slot = self.slot("i32", "0")
            condition = self.condition()
            old = self.define("load i32, ptr " + slot)
            self.emit("store i32 %s, ptr %s" % (self.define("select i1 %s, i32 %d, i32 %s" % (condition, rng.choice([1, 3]), old)), slot))
            return
        type = self.type if self.real() or rng.random() < 0.6 else rng.choice(INTEGERS)
        slot = self.slot(type, self.constant(type))
        value = self.cast(self.value(), self.type, type)
        old = self.define("load %s, ptr %s" % (type, slot))
        if self.real(type):
            name = rng.choice("fadd fadd fmul fmuladd fsub minnum maxnum".split())
            if name == "fmuladd":
                value = self.call(name, type, value, self.cast(self.value(), self.type, type), old)
            elif name in ("minnum", "maxnum"):
                value = self.call(name, type, old, value)
            else:
                value = self.define("%s%s %s %s, %s" % (name, self.flags(), type, old, value))
        else:
            name = rng.choice("add add add sub mul and or xor smin smax umin umax".split())
            value = self.call(name, type, old, value) if name.endswith(("min", "max")) else self.define("%s %s %s, %s" % (name, type, old, value))
        self.emit("store %s %s, ptr %s" % (type, value, slot))

    def guarded(self, statement):
        """Runs the statement only if a condition holds, and maybe another one otherwise."""
        inner, other, after = self.block(), self.block(), self.block()
        known = list(self.known)
        self.emit("br i1 %s, label %%%s, label %%%s" % (self.condition(), inner, other))
        outer = [value for value in self.known if value not in known] + known
        self.start(inner)
        statement()
        self.emit("br label %" + after)
        self.start(other)
        self.known = list(outer)
        if self.rng.random() < 0.4:
            self.store()
        self.emit("br label %" + after)
        self.start(after)
        self.known = list(outer)

    def store(self):
        type = self.type if self.real() or self.rng.random() < 0.8 else self.rng.choice(INTEGERS)
        value = self.cast(self.value(), self.type, type)
        self.emit("store %s %s, ptr %s" % (type, value, self.address(type, self.rng.choice(["%p", "%p", "%p", "%q"]))))

    def recurrence(self):
        """The value from the iteration before"""
        slot = self.slot(self.type, self.constant())
        self.known.append(self.define("load %s, ptr %s" % (self.type, slot)))
        return slot

    def statement(self):
        rng, choice = self.rng, self.rng.random()
        if choice < 0.4:
            self.store()
        elif choice < 0.65:
            self.reduction()
        elif choice < 0.8:
            self.guarded(self.reduction if rng.random() < 0.4 else self.store)
        elif choice < 0.9:
            # Another induction variable
            type = rng.choice(INTEGERS)
            slot = self.slot(type, "0")
            value = self.define("load %s, ptr %s" % (type, slot))
            self.known.append(self.cast(value, type, self.type))
            self.emit("store %s %s, ptr %s" % (type, self.define("add %s %s, %d" % (type, value, rng.choice([1, 2, 3, -1]))), slot))
        else:
            self.value()

    def text(self):
        rng, type = self.rng, self.counter
        header, latch, end = (self.block() for _ in range(3))
        down = rng.random() < 0.15
        step = rng.choice([1, 1, 1, 1, 1, 2])
        counts = rng.choice(["%n"] * 5 + ["16", "17", "64", "5"])
        outer = rng.random() < 0.1
        self.emit("br label %" + header)
        self.start(header)
        slot = self.slot(type, "%n.wide" if down else "0")
        self.index = self.define("load %s, ptr %s" % (type, slot))
        if down:
            # From the limit down to zero
            counts = "%n"
            self.index = self.define("add nsw %s %s, -1" % (type, self.index))
            following = self.index
        recurrences = [self.recurrence() for _ in range(rng.choice([0, 0, 0, 1, 1, 2]))]
        for _ in range(rng.choice([1, 1, 2, 2, 3, 4])):
            self.statement()
        for recurrence in recurrences:
            self.emit("store %s %s, ptr %s" % (self.type, self.value(), recurrence))
        if rng.random() < 0.12:
            after = self.block()
            self.emit("br i1 %s, label %%%s, label %%%s" % (self.condition(), end, after))
            self.start(after)
        self.emit("br label %" + latch)
        self.start(latch)
        if not down:
            following = self.define("add%s %s %s, %d" % (rng.choice([" nsw", " nuw nsw", " nuw nsw", ""]), type, self.index, step))
        self.emit("store %s %s, ptr %s" % (type, following, slot))
        if down:
            test = self.define("icmp eq %s %s, 0" % (type, following))
        else:
            test = self.define("icmp %s %s %s, %s" % ("eq" if step == 1 and rng.random() < 0.6 else rng.choice(["sge", "uge"]), type, following, "%n.wide" if counts == "%n" else counts))
        hints = []
        if rng.random() < 0.15:
            hints.append('!{!"llvm.loop.vectorize.width", i32 %d}' % rng.choice([1, 2, 4, 8, 16]))
        if rng.random() < 0.15:
            hints.append('!{!"llvm.loop.interleave.count", i32 %d}' % rng.choice([1, 2, 3, 4]))
        if rng.random() < 0.15:
            hints.append('!{!"llvm.loop.vectorize.predicate.enable", i1 true}')
        if rng.random() < 0.3:
            hints.append('!{!"llvm.loop.vectorize.enable", i1 true}')
        self.hints = hints
        self.emit("br i1 %s, label %%%s, label %%%s%s" % (test, end, header, ", !llvm.loop !HINTS" if hints else ""))
        self.start(end)
        total = "0"
        for i, (kind, _) in enumerate(self.slots):
            value = self.cast(self.define("load %s, ptr %%s%d" % (kind, i)), kind, "i64")
            total = self.define("xor i64 %s, %s" % (self.define("mul i64 %s, 31" % total), value))
        self.emit("ret i64 " + total)
        slots = ["  %%s%d = alloca %s" % (i, kind) for i, (kind, _) in enumerate(self.slots)]
        slots += ["  store %s %s, ptr %%s%d" % (kind, first, i) for i, (kind, first) in enumerate(self.slots)]
        alias = rng.choice(["", "", " noalias"])
        attributes = rng.choice([" nounwind", " nounwind", " nounwind optsize", " nounwind mustprogress"]) if not self.runs or rng.random() < 0.5 else " nounwind"
        wide = ["  %n.wide = " + ("zext i32 %n to i64" if type == "i64" else "add i32 %n, 0")]
        return "define i64 @%s(ptr%s %%p, ptr%s %%q, i32 %%n, %s %%x)%s #0 {\nentry:\n%s\n}\n" % (self.name, alias, alias, self.type, attributes, "\n".join(wide + slots + self.lines))


def program(seed, runs):
    """The module, and the options for loop-vectorize"""
    rng = random.Random(seed)
    fast = rng.random() < 0.6
    loops = [Loop(rng, "f%d" % i, runs, fast) for i in range(4)]
    texts, number, metadata = [], 0, []
    for loop in loops:
        text = loop.text()
        if loop.hints:
            text = text.replace("!HINTS", "!%d" % number)
            operands = ["!%d" % number] + ["!%d" % (number + 1 + i) for i in range(len(loop.hints))]
            metadata.append("!%d = distinct !{%s}" % (number, ", ".join(operands)))
            metadata += ["!%d = %s" % (number + 1 + i, hint) for i, hint in enumerate(loop.hints)]
            number += len(operands)
        texts.append(text)
    calls = []
    for i, loop in enumerate(loops):
        for count in (1, 2, 5, 16, 33, 67):
            name = "%%r%d.%d" % (i, count)
            # Overlapping arrays now and then, unless the function rules them out
            second = "@b" if count != 33 or "noalias" in texts[i] else "getelementptr (i8, ptr @a, i64 %d)" % rng.choice([64, 72, 80, 96])
            calls.append("  call void @fill()\n  %s = call i64 @%s(ptr getelementptr (i8, ptr @a, i64 64), ptr %s, i32 %d, %s %s)\n  call void @show(i64 %s)" % (
                name, loop.name, second.replace("@b", "getelementptr (i8, ptr @b, i64 64)"), count, loop.type, "3.0" if loop.real() else "3", name))
    intrinsics = sorted(set().union(*(loop.intrinsics for loop in loops)))
    module = HEAD + "\n".join(intrinsics) + "\n" + "\n".join(texts) + MAIN.replace("FILLMASK", rng.choice(["-1", "63"]))
    module += "define i32 @main() {\nentry:\n%s\n  ret i32 0\n}\n" % "\n".join(calls)
    module += 'attributes #0 = { "target-cpu"="%s" }\n' % (rng.choice(CPUS) if not runs else rng.choice(CPUS[:7])) + "\n".join(metadata) + "\n"
    options = rng.choice([[], [], ["-force-vector-width=%d" % rng.choice([2, 4, 8]), "-force-vector-interleave=%d" % rng.choice([1, 2, 3])]])
    options = options + rng.choice([[], [], ["-prefer-inloop-reductions"], ["-prefer-predicate-over-epilogue=predicate-dont-vectorize"], ["-prefer-predicate-over-epilogue=predicate-else-scalar-epilogue"],
                                    ["-epilogue-vectorization-force-VF=%d" % rng.choice([2, 4])], ["-vectorizer-maximize-bandwidth"], ["-enable-interleaved-mem-accesses=false"],
                                    ["-force-ordered-reductions"], ["-enable-early-exit-vectorization=false"], ["-force-target-instruction-cost=1"]])
    return module.encode(), options, fast


def compare_text(seed, keep):
    data, options, _ = program(seed, False)
    code, module, messages = ir.run([ir.ORACLE / "opt", "-S", "-passes=mem2reg,instcombine<no-verify-fixpoint>,simplifycfg,loop-simplify,lcssa", "-o", "-"], data)
    if code != 0:
        sys.exit("seed %d: %s" % (seed, messages))
    prepared = module.encode("latin1")
    results = []
    for pipeline, source in (("loop-vectorize", prepared), ("default<O3>", data)):
        # The other vectorizer is not ported yet.
        words = options + (["-vectorize-slp=false"] if pipeline != "loop-vectorize" else [])
        expected = ir.run([ir.ORACLE / "opt", "-S", "-passes=" + pipeline, *words, "-o", "-"], source)
        if expected[0] != 0:
            continue
        ours = ir.run([ir.BLLC, "-emit-llvm", "-passes=" + pipeline, *words], source)
        result = None
        if ours[0] != 0:
            result = "failed"
        elif ir.normalize(expected[1]) != ir.normalize(ours[1]):
            result = "diff" if ir.run([ir.ORACLE / "opt", "-passes=verify", "-disable-output"], ours[1].encode("latin1"))[0] == 0 else "invalid"
        if result:
            results.append("seed %d: %s with %s %s %s" % (seed, result, pipeline, " ".join(words), ours[2][:200].strip() if result == "failed" else ""))
            if keep:
                (pathlib.Path(keep) / ("%d.%s.ll" % (seed, "loop" if pipeline == "loop-vectorize" else "o3"))).write_bytes(source)
    return results


def compare_run(seed, keep):
    data, options, fast = program(seed, True)
    with tempfile.TemporaryDirectory() as directory:
        base = directory + "/"

        def command(*words):
            subprocess.run(words, check=True, capture_output=True, timeout=300)

        def output(name):
            command("cc", "-no-pie", base + name + ".o", "-lm", "-o", base + name)
            result = subprocess.run([base + name], capture_output=True, timeout=60)
            return result.returncode, result.stdout
        try:
            pathlib.Path(base + "source.ll").write_bytes(data)
            words = ["-passes=default<O3>", "-vectorize-slp=false", *options, base + "source.ll", "-o"]
            command(ir.BLLC, "-emit-llvm", *words, base + "ours.ll")
            command(ir.BLLC, "-filetype=obj", base + "ours.ll", "-o", base + "ours.o")
            command(ir.ORACLE / "opt", "-S", *words, base + "upstream.ll")
            command(ir.ORACLE / "llc", "-filetype=obj", base + "upstream.ll", "-o", base + "upstream.o")
            results = {name: output(name) for name in ("ours", "upstream")}
            # The sign and the payload of a NaN are not fixed.
            if not fast and b" x float" not in data and b"= load float" not in data and b"= load double" not in data:
                command(ir.ORACLE / "llc", "-O0", "-filetype=obj", base + "source.ll", "-o", base + "plain.o")
                results["plain"] = output("plain")
            if all(result == results["ours"] for result in results.values()):
                return []
            problem = "the output differs from that of " + ", ".join(name for name, result in results.items() if result != results["ours"])
        except subprocess.CalledProcessError as error:
            problem = "%s: %s" % (pathlib.Path(error.cmd[0]).name, error.stderr.decode("latin1").strip()[:300])
        except subprocess.TimeoutExpired as error:
            problem = "timeout"
        if keep:
            (pathlib.Path(keep) / ("%d.run.ll" % seed)).write_bytes(data)
        return ["seed %d: %s (%s)" % (seed, problem, " ".join(options))]


def main():
    arguments = sys.argv[1:]
    keep = None
    if arguments[0] == "--keep":
        keep, arguments = arguments[1], arguments[2:]
        os.makedirs(keep, exist_ok=True)
    check = compare_text
    if arguments[0] == "--run":
        check, arguments = compare_run, arguments[1:]
    seeds = range(int(arguments[0]), int(arguments[1]) + 1)
    failures = 0
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("JOBS", os.cpu_count()))) as pool:
        for results in pool.map(lambda seed: check(seed, keep), seeds):
            failures += bool(results)
            for result in results:
                print(result, flush=True)
    print("%d of %d programs agree" % (len(seeds) - failures, len(seeds)))
    return int(failures != 0)


if __name__ == "__main__":
    sys.exit(main())
