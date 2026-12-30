#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Prints a random module that calls six functions and prints everything they compute.

usage: random-ir.py <seed> [all | main | functions]

The functions use integers of many widths, floating point numbers, vectors, intrinsics, a loop with phi nodes, and many
arguments. Nothing in them is undefined, so every correct compiler gives the same output. "main" and "functions" print the
two halves of the module, to compile them separately.
"""
import random
import sys

WIDTHS = [1, 3, 7, 8, 13, 16, 17, 24, 31, 32, 33, 48, 63, 64, 65, 96, 100, 127, 128]
FLOATS = ["0.0", "-0.0", "1.0", "-1.5", "2.5", "1000.0", "-3.25", "65536.0", "4294967296.0", "0.5", "-123456.0"]
HEADER = r"""target triple = "x86_64-unknown-linux-gnu"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
@integer = private constant [14 x i8] c"%016lx%016lx\0A\00"
@number = private constant [4 x i8] c"%a \00"
declare i32 @printf(ptr, ...)"""


# Types: ("i", width), ("f", "float" or "double"), ("v", count, element).
def text(type):
    if type[0] == "i":
        return "i%d" % type[1]
    return type[1] if type[0] == "f" else "<%d x %s>" % (type[1], text(type[2]))


def suffix(type):
    if type[0] == "v":
        return "v%d%s" % (type[1], suffix(type[2]))
    return text(type) if type[0] == "i" else {"float": "f32", "double": "f64"}[type[1]]


def with_element(type, element):
    return ("v", type[1], element) if type[0] == "v" else element


def splat(type, value):
    if type[0] != "v":
        return str(value)
    return "<%s>" % ", ".join("%s %s" % (text(type[2]), value) for _ in range(type[1]))


class Generator:
    def __init__(self, seed):
        self.random = random.Random(seed)
        self.odd_vectors = seed % 4 == 0
        self.declarations = set()

    def choose(self, *options):
        return self.random.choice(options)

    def constant(self, type):
        if type[0] == "v":
            return "<%s>" % ", ".join("%s %s" % (text(type[2]), self.constant(type[2])) for _ in range(type[1]))
        if type[0] == "f":
            return self.random.choice(FLOATS)
        width = type[1]
        value = self.random.getrandbits(width)
        if self.random.random() < 0.3:
            value = self.choose(0, 1, 2, -1, 1 << (width - 1), (1 << (width - 1)) - 1, width - 1, width // 2)
        value &= (1 << width) - 1
        if width == 1:
            return "true" if value else "false"
        return str(value - (1 << width) if value >> (width - 1) else value)

    def type(self):
        if self.random.random() < 0.2:
            widths = [8, 16, 32, 64] + ([1, 4, 7, 12, 24, 33, 48] if self.odd_vectors else [])
            element = self.choose(("i", self.random.choice(widths)), ("f", "float"), ("f", "double"))
            return ("v", self.choose(2, 3, 4, 8), element)
        if self.random.random() < 0.72:
            return ("i", self.random.choice(WIDTHS))
        return ("f", self.choose("float", "double"))

    # Values of the current function

    def new(self, operation, type):
        self.count += 1
        name = "%%v%d" % self.count
        self.lines.append("  %s = %s" % (name, operation))
        self.values.setdefault(type, []).append(name)
        return name

    def get(self, type):
        if self.values.get(type) and self.random.random() < 0.8:
            return self.random.choice(self.values[type][-6:])
        return self.constant(type)

    def call(self, name, result, arguments):
        self.declarations.add("declare %s @%s(%s)" % (result, name, ", ".join(type for type, _ in arguments)))
        return "call %s @%s(%s)" % (result, name, ", ".join("%s %s" % argument for argument in arguments))

    def intrinsic(self, name, type, arguments, result=None):
        return self.call("llvm.%s.%s" % (name, suffix(type)), text(result or type), arguments)

    def step(self):
        type = self.type()
        kind = self.random.randrange(20)
        name = text(type)
        if kind == 0:
            condition = self.random.choice(self.values.get(("i", 1), ["true"]))
            self.new("select i1 %s, %s %s, %s %s" % (condition, name, self.get(type), name, self.get(type)), type)
        elif type[0] == "v" and kind < 4:
            self.vector_step(type, kind)
        elif (type[2] if type[0] == "v" else type)[0] == "f":
            self.float_step(type, kind)
        else:
            self.integer_step(type, kind)

    def vector_step(self, type, kind):
        name, element = text(type), type[2]
        if kind == 1:
            self.new("extractelement %s %s, i32 %d" % (name, self.get(type), self.random.randrange(type[1])), element)
        elif kind == 2:
            self.new("insertelement %s %s, %s %s, i32 %d" % (
                name, self.get(type), text(element), self.get(element), self.random.randrange(type[1])), type)
        else:
            count = self.choose(2, 4, 8)
            mask = ", ".join("i32 %d" % self.random.randrange(2 * type[1]) for _ in range(count))
            self.new("shufflevector %s %s, %s %s, <%d x i32> <%s>" % (
                name, self.get(type), name, self.get(type), count, mask), ("v", count, element))

    def float_step(self, type, kind):
        name, element = text(type), type[2] if type[0] == "v" else type
        if kind < 11:
            self.new("%s %s %s, %s" % (self.choose("fadd", "fsub", "fmul", "fdiv"), name, self.get(type), self.get(type)), type)
        elif kind < 13:
            predicate = self.choose("oeq", "ogt", "oge", "olt", "ole", "one", "ord", "ueq", "ugt", "uge", "ult", "ule", "une", "uno")
            self.new("fcmp %s %s %s, %s" % (predicate, name, self.get(type), self.get(type)), with_element(type, ("i", 1)))
        elif kind < 15:
            result = with_element(type, ("i", self.choose(8, 16, 32, 33, 64, 100) if type[0] != "v" else self.choose(8, 16, 32, 64)))
            function = "llvm.%s.sat.%s.%s" % (self.choose("fptosi", "fptoui"), suffix(result), suffix(type))
            self.new(self.call(function, text(result), [(name, self.get(type))]), result)
        elif kind < 16:
            result = with_element(type, ("f", "double" if element[1] == "float" else "float"))
            self.new("%s %s %s to %s" % ("fpext" if element[1] == "float" else "fptrunc", name, self.get(type), text(result)), result)
        else:
            function = self.choose("fabs", "sqrt", "floor", "copysign", "minimum", "maximum", "trunc", "rint")
            count = 2 if function in ("copysign", "minimum", "maximum") else 1
            self.new(self.intrinsic(function, type, [(name, self.get(type)) for _ in range(count)]), type)

    def integer_step(self, type, kind):
        name, element = text(type), type[2] if type[0] == "v" else type
        width = element[1]
        if kind < 8:
            operation = self.choose("add", "sub", "mul", "and", "or", "xor")
            self.new("%s %s %s, %s" % (operation, name, self.get(type), self.get(type)), type)
        elif kind < 10:
            amount = splat(type, self.random.randrange(width) if width > 1 else "false")
            if width > 1 and self.random.random() < 0.5:
                mask = (1 << (width.bit_length() - 1)) - 1
                amount = self.new("and %s %s, %s" % (name, self.get(type), splat(type, mask)), type)
            self.new("%s %s %s, %s" % (self.choose("shl", "lshr", "ashr"), name, self.get(type), amount), type)
        elif kind < 11:
            if width < 4:
                return
            # Neither 0 nor -1.
            operation = self.choose("udiv", "urem", "sdiv", "srem")
            divisor = splat(type, self.choose(3, 4, 5, 7, -3))
            if self.random.random() < 0.7:
                divisor = self.new("lshr %s %s, %s" % (name, self.get(type), splat(type, 3)), type)
                divisor = self.new("or %s %s, %s" % (name, divisor, splat(type, 1)), type)
            self.new("%s %s %s, %s" % (operation, name, self.get(type), divisor), type)
        elif kind < 13:
            predicate = self.choose("eq", "ne", "ugt", "uge", "ult", "ule", "sgt", "sge", "slt", "sle")
            self.new("icmp %s %s %s, %s" % (predicate, name, self.get(type), self.get(type)), with_element(type, ("i", 1)))
        elif kind < 16:
            other = self.random.choice([w for w in ([8, 16, 32, 64] if type[0] == "v" else WIDTHS) if w != width])
            result = with_element(type, ("i", other))
            operation = self.choose("zext", "sext") if other > width else "trunc"
            self.new("%s %s %s to %s" % (operation, name, self.get(type), text(result)), result)
        elif kind < 17:
            result = with_element(type, ("f", self.choose("float", "double")))
            self.new("%s %s %s to %s" % (self.choose("sitofp", "uitofp"), name, self.get(type), text(result)), result)
        elif kind == 17 and type[0] == "v":
            reduction = "vector.reduce." + self.choose("add", "xor", "smax", "umin")
            self.new(self.intrinsic(reduction, type, [(name, self.get(type))], element), element)
        else:
            self.integer_intrinsic(type, width)

    def integer_intrinsic(self, type, width):
        name = text(type)
        operand = lambda: (name, self.get(type))
        function = self.choose("ctpop", "ctlz", "cttz", "bitreverse", "fshl", "fshr", "abs", "umax", "smin", "uadd.sat", "ssub.sat",
                               "sadd.sat", "usub.sat", "bswap", "overflow", "compare", "bitcast")
        if function == "bitcast":
            if type == ("i", 64):
                self.new("bitcast i64 %s to <4 x i16>" % self.get(type), ("v", 4, ("i", 16)))
            elif type == ("i", 128):
                self.new("bitcast i128 %s to <8 x i16>" % self.get(type), ("v", 8, ("i", 16)))
            elif type[0] == "v" and width * type[1] == 64:
                self.new("bitcast %s %s to i64" % (name, self.get(type)), ("i", 64))
        elif function == "overflow":
            operation = self.choose("uadd", "sadd", "usub", "ssub", "umul", "smul")
            if type[0] == "v" or (operation == "smul" and width > 64):
                return
            pair = "{ %s, i1 }" % name
            result = self.new(self.call("llvm.%s.with.overflow.%s" % (operation, suffix(type)), pair, [operand(), operand()]), pair)
            self.new("extractvalue %s %s, 1" % (pair, result), ("i", 1))
            self.new("extractvalue %s %s, 0" % (pair, result), type)
        elif function == "compare":
            result = with_element(type, ("i", 8))
            if width > 1:
                full_name = "llvm.%s.%s.%s" % (self.choose("ucmp", "scmp"), suffix(result), suffix(type))
                self.new(self.call(full_name, text(result), [operand(), operand()]), result)
        elif function in ("ctlz", "cttz", "abs"):
            self.new(self.intrinsic(function, type, [operand(), ("i1", "false")]), type)
        elif function in ("fshl", "fshr"):
            self.new(self.intrinsic(function, type, [operand(), operand(), operand()]), type)
        elif function in ("ctpop", "bitreverse") or (function == "bswap" and width % 16 == 0):
            self.new(self.intrinsic(function, type, [operand()]), type)
        elif function != "bswap":
            self.new(self.intrinsic(function, type, [operand(), operand()]), type)

    # Functions

    def show(self, type, value, lines, hint):
        """Prints a value. All NaNs look the same."""
        for i in range(type[1] if type[0] == "v" else 1):
            name, current = "%%show%s.%d" % (hint, i), value
            element = type
            if type[0] == "v":
                element = type[2]
                lines.append("  %s.e = extractelement %s %s, i32 %d" % (name, text(type), value, i))
                current = name + ".e"
            if element[0] == "f":
                if element[1] == "float":
                    lines.append("  %s.d = fpext float %s to double" % (name, current))
                    current = name + ".d"
                lines.append("  %s.n = fcmp uno double %s, 0.0" % (name, current))
                lines.append("  %s.s = select i1 %s.n, double 7.0, double %s" % (name, name, current))
                lines.append("  call i32 (ptr, ...) @printf(ptr @number, double %s.s)" % name)
                continue
            if element[1] < 128:
                lines.append("  %s.z = zext %s %s to i128" % (name, text(element), current))
                current = name + ".z"
            lines.append("  %s.l = trunc i128 %s to i64" % (name, current))
            lines.append("  %s.h = lshr i128 %s, 64" % (name, current))
            lines.append("  %s.k = trunc i128 %s.h to i64" % (name, name))
            lines.append("  call i32 (ptr, ...) @printf(ptr @integer, i64 %s.k, i64 %s.l)" % (name, name))

    def function(self, index):
        self.values, self.count, self.lines = {}, 0, []
        parameters = [self.type() for _ in range(self.random.randrange(3, 12))]
        for i, type in enumerate(parameters):
            self.values.setdefault(type, []).append("%%a%d" % i)
        for _ in range(self.random.randrange(10, 35)):
            self.step()
        phis = [self.type() for _ in range(3)]
        starts = [self.get(type) for type in phis]
        entry, self.lines = self.lines, []
        for i, type in enumerate(phis):
            self.values.setdefault(type, []).append("%%phi%d" % i)
        for _ in range(self.random.randrange(5, 25)):
            self.step()
        nexts = []
        for i, type in enumerate(phis):
            others = [value for value in self.values[type] if value != "%%phi%d" % i]
            nexts.append(self.random.choice(others) if others else self.constant(type))
        types = [type for type in self.values if isinstance(type, tuple)]
        self.random.shuffle(types)
        exit = []
        for i, type in enumerate(types[:8]):
            self.show(type, self.values[type][-1], exit, str(i))
        result = self.random.choice(types)
        exit.append("  ret %s %s" % (text(result), self.values[result][-1]))
        loop = ["  %%phi%d = phi %s [ %s, %%entry ], [ %s, %%loop ]" % (i, text(type), starts[i], nexts[i])
                for i, type in enumerate(phis)]
        signature = ", ".join("%s %%a%d" % (text(type), i) for i, type in enumerate(parameters))
        lines = ["define %s @f%d(%s) {" % (text(result), index, signature), "entry:"] + entry + ["  br label %loop", "loop:"]
        lines += ["  %i = phi i32 [ 0, %entry ], [ %next, %loop ]"] + loop + self.lines
        lines += ["  %next = add i32 %i, 1", "  %again = icmp ult i32 %next, 4", "  br i1 %again, label %loop, label %exit", "exit:"]
        return parameters, result, "\n".join(lines + exit + ["}"])

    def module(self, part):
        functions = [self.function(i) for i in range(6)]
        main = ["define i32 @main() {"]
        for i, (parameters, result, _) in enumerate(functions):
            for j in range(3):
                name = "%d.%d" % (i, j)
                arguments = ", ".join("%s %s" % (text(type), self.constant(type)) for type in parameters)
                main.append("  %%r%s = call %s @f%d(%s)" % (name, text(result), i, arguments))
                self.show(result, "%r" + name, main, name)
        main += ["  ret i32 0", "}"]
        lines = [HEADER]
        if part == "main":
            for i, (parameters, result, _) in enumerate(functions):
                lines.append("declare %s @f%d(%s)" % (text(result), i, ", ".join(map(text, parameters))))
        else:
            lines += sorted(self.declarations) + [body for _, _, body in functions]
        return "\n".join(lines + (main if part != "functions" else [])) + "\n"


if __name__ == "__main__":
    sys.stdout.write(Generator(int(sys.argv[1])).module(sys.argv[2] if len(sys.argv) > 2 else "all"))
