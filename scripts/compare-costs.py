#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Compares the costs of instructions in bllc's cost model with those of upstream's.

usage: compare-costs.py <triple>[:<cpu>[:<features>]]...    the triple "none" stands for the target-independent defaults

The input is generated: arithmetic, comparisons, casts, shuffles and intrinsics over many types, most of which the tables of
targets list one by one. Each cost has to be the same as upstream's.
"""
import collections
import concurrent.futures
import os
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
ORACLE = pathlib.Path(os.environ["ORACLE"])
BLLC = os.environ.get("BLLC", str(ROOT / "build/Release_Linux64/bllc/bllc"))
KINDS = ["size-latency", "code-size", "throughput"]

INTS = (["i1", "i7", "i8", "i16", "i24", "i32", "i64", "i128", "<3 x i32>", "<2 x i1>", "<8 x i1>"]
        + ["<%d x i%d>" % (n, bits) for bits in (8, 16, 32, 64) for n in (2, 4, 8, 16, 32, 64) if n * bits <= 1024])
FLOATS = ["half", "float", "double", "x86_fp80", "fp128"] + ["<%d x %s>" % (n, t) for t in ("float", "double") for n in (2, 4, 8, 16)]
SUFFIX = {"half": "f16", "float": "f32", "double": "f64", "x86_fp80": "f80", "fp128": "f128"}
SIZES = {"half": 16, "float": 32, "double": 64, "x86_fp80": 80, "fp128": 128}


def parts(type):
    """Number of elements, or 0 for a scalar, and the element type."""
    match = re.fullmatch(r"<(\d+) x (\w+)>", type)
    return (int(match[1]), match[2]) if match else (0, type)


def constant(type, value):
    count, element = parts(type)
    return "splat (%s %s)" % (element, value) if count else value


def suffix(type):
    count, element = parts(type)
    return ("v%d" % count if count else "") + SUFFIX.get(element, element)


def arithmetic(type, operations, constants):
    count, element = parts(type)
    for operation in operations:
        yield "%s %s %%a, %%b" % (operation, type)
        for value in constants:
            yield "%s %s %%a, %s" % (operation, type, constant(type, value))
        if count and element in ("i8", "i16", "i32", "i64"):
            yield "%s %s %%a, <%s>" % (operation, type, ", ".join("%s %d" % (element, i % 7 + 1) for i in range(count)))


def float_instructions(type):
    yield from arithmetic(type, ["fadd", "fsub", "fmul", "fdiv"], ["2.0"] if parts(type)[1] in ("float", "double") else [])
    yield "fneg %s %%a" % type
    for predicate in "oeq one ueq olt uno une oge".split():
        yield "fcmp %s %s %%a, %%b" % (predicate, type)
    for count, names in ((1, "sqrt fabs floor ceil trunc rint nearbyint round canonicalize sin exp log"),
                         (2, "copysign minnum maxnum maximum minimum pow"), (3, "fma fmuladd")):
        for name in names.split():
            yield "call %s @llvm.%s.%s(%s)" % (type, name, suffix(type), ", ".join(["%s %%a" % type] * count))


def int_instructions(type):
    count, element = parts(type)
    yield from arithmetic(type, "add sub mul sdiv srem udiv urem shl lshr ashr and or xor".split(), ["1"] if element == "i1" else ["4", "-4", "3"])
    for predicate in "eq ne ult ule ugt sge slt".split():
        yield "icmp %s %s %%a, %%b" % (predicate, type)
        yield "icmp %s %s %%a, %s" % (predicate, type, constant(type, "1"))
    if type == "i1":
        return

    def call(name, *operands, result=type):
        return "call %s @llvm.%s.%s(%s)" % (result, name, suffix(type), ", ".join(operands))
    a, b = "%s %%a" % type, "%s %%b" % type
    for name in "abs ctlz cttz".split():
        yield call(name, a, "i1 true")
        yield call(name, a, "i1 false")
    for name in ["ctpop", "bitreverse"] + (["bswap"] if element in ("i16", "i32", "i64", "i128") else []):
        yield call(name, a)
    for name in "smax smin umax umin sadd.sat uadd.sat ssub.sat usub.sat".split():
        yield call(name, a, b)
    yield call("fshl", a, b, b)
    yield call("fshr", a, b, b)
    yield call("fshl", a, a, b)
    yield call("fshl", a, a, "%s %s" % (type, constant(type, "3")))
    if not count:
        for name in "sadd umul smul uadd".split():
            yield call(name + ".with.overflow", a, b, result="{ %s, i1 }" % type)


def vector_instructions(type):
    count, element = parts(type)
    for i in sorted({0, 1, count // 2, count - 1}):
        yield "extractelement %s %%a, i32 %d" % (type, i)
        yield "insertelement %s %%a, %s %%e, i32 %d" % (type, element, i)
    yield "insertelement %s poison, %s %%e, i32 0" % (type, element)
    yield "extractelement %s %%a, i32 %%i" % type
    yield "insertelement %s %%a, %s %%e, i32 %%i" % (type, element)
    every = range(count)
    one = [[0] * count, [1] * count, every[::-1], [(i * 3 + 1) % count for i in every], [i // 2 for i in every],
           [i ^ 1 if i ^ 1 < count else i for i in every]]
    if count >= 4:
        one += [every[:count // 2], every[count // 2:], every[1:count // 2 + 1]]
    two = [[(i * 3 + 1) % (2 * count) for i in every], [i if i % 2 else i + count for i in every], [i // 2 + i % 2 * count for i in every],
           [i + 1 for i in every], range(2 * count)]
    for masks, second in ((one, "poison"), (two, "%b")):
        for mask in masks:
            yield "shufflevector %s %%a, %s %s, <%d x i32> <%s>" % (type, type, second, len(mask), ", ".join("i32 %d" % i for i in mask))


def casts(count):
    """The casts between types of this many elements, and the parameters they need."""
    def of(element):
        return "<%d x %s>" % (count, element) if count > 1 else element

    def value(element):
        return "%s %%x%d_%s" % (of(element), count, element)
    ints = ["i1", "i8", "i16", "i32", "i64"] + (["i128"] if count == 1 else [])
    floats = ["half", "float", "double"] + (["x86_fp80", "fp128"] if count == 1 else [])
    lines = []
    for a in ints:
        for b in ints:
            if a != b:
                lines += ["%s %s to %s" % (cast, value(a), of(b)) for cast in (("zext", "sext") if int(a[1:]) < int(b[1:]) else ("trunc",))]
        for f in floats:
            lines += ["%s %s to %s" % (cast, value(a), of(f)) for cast in ("sitofp", "uitofp")]
            lines += ["%s %s to %s" % (cast, value(f), of(a)) for cast in ("fptosi", "fptoui")]
    for a in floats:
        for b in floats:
            if a != b:
                lines.append("%s %s to %s" % ("fpext" if SIZES[a] < SIZES[b] else "fptrunc", value(a), of(b)))
    lines += ["bitcast %s to %s" % (value("i32"), of("float")), "bitcast %s to %s" % (value("double"), of("i64"))]
    if count > 1:
        lines.append("bitcast %s to <%d x i16>" % (value("i64"), 4 * count))
    return lines, [value(element) for element in ints + floats]


def reductions(element):
    """Reductions of vectors with this element, and the vectors they need."""
    counts = [2, 3, 4, 5, 6, 8, 10, 12, 16, 24, 32, 40]
    lines = []
    for count in counts:
        vector = "<%d x %s> %%r%d" % (count, element, count)
        for name in "fmin fmax fminimum fmaximum".split() if element in SIZES else "add mul and or xor smin smax umin umax".split():
            lines.append("call %s @llvm.vector.reduce.%s.v%d%s(%s)" % (element, name, count, SUFFIX.get(element, element), vector))
    return lines, ["<%d x %s> %%r%d" % (count, element, count) for count in counts]


def function(name, parameters, lines):
    body = "\n".join("  %%v%d = %s" % line for line in enumerate(lines))
    return "define void @%s(%s) ATTRIBUTES {\n%s\n  ret void\n}\n" % (name, ", ".join(parameters), body)


def generate():
    functions = []
    for type in INTS + FLOATS:
        count, element = parts(type)
        lines = list((float_instructions if type in FLOATS else int_instructions)(type))
        lines.append("select i1 %%s, %s %%a, %s %%b" % (type, type))
        parameters = ["%s %%a" % type, "%s %%b" % type, "i1 %s", "ptr %p", "i32 %i"]
        if count:
            parameters += ["<%d x i1> %%c" % count, "%s %%e" % element]
            lines.append("select <%d x i1> %%c, %s %%a, %s %%b" % (count, type, type))
            lines += vector_instructions(type)
        else:
            lines.append("load %s, ptr %%p" % type)
        functions.append(function("f%d" % len(functions), parameters, lines))
    for count in (1, 2, 4, 8, 16, 32):
        lines, parameters = casts(count)
        functions.append(function("casts%d" % count, parameters, lines))
    for element in ("i1", "i8", "i16", "i32", "i64", "float", "double"):
        lines, parameters = reductions(element)
        functions.append(function("reductions_" + element, parameters, lines))
    text = "\n".join(functions)
    declarations = set()
    for result, name, operands in re.findall(r"call (.*?) (@llvm[^(]*)\((.*)\)", text):
        types = re.sub(r" (%\w+|true|false|splat \([^)]*\)|\d+)(?=,|$)", "", operands)
        declarations.add("declare %s %s(%s)" % (result, name, types))
    return text + "\n" + "\n".join(sorted(declarations)) + "\n"


def costs(program, module, kind):
    options = ["-emit-llvm", "-o", os.devnull] if program == BLLC else ["-disable-output"]
    result = subprocess.run([program, "-passes=print<cost-model>", "-cost-kind=" + kind, *options], input=module, capture_output=True)
    lines = [line for line in result.stderr.decode().splitlines() if line.startswith("Cost Model:")]
    return [((re.search(r"cost of (\S+)", line) or [None, None])[1], line.split("instruction:")[-1].strip()) for line in lines]


def compare(target, text):
    triple, cpu, features = (target + "::").split(":")[:3]
    module = "" if triple == "none" else 'target triple = "%s"\n' % triple
    attributes = ' "target-cpu"="%s"' % cpu if cpu else ""
    if features:
        attributes += ' "target-features"="%s"' % features
    module += text.replace(" ATTRIBUTES", attributes)
    # opt adds the data layout.
    module = subprocess.run([ORACLE / "opt", "-S", "-o", "-"], input=module.encode(), capture_output=True, check=True).stdout
    counts, differences = collections.Counter(), []
    for kind in KINDS:
        want, got = costs(ORACLE / "opt", module, kind), costs(BLLC, module, kind)
        if not want or len(want) != len(got):
            counts["different"] += 1
            differences.append("%s %s: %d costs instead of %d" % (target, kind, len(got), len(want)))
            continue
        for (expected, instruction), (cost, _) in zip(want, got):
            result = "same" if cost == expected else "unsupported" if cost is None else "different"
            counts[result] += 1
            if result != "same":
                differences.append("%s %s: %s instead of %s for %s" % (target, kind, cost, expected, instruction))
    return dict(counts), differences


def main():
    text = generate()
    failed = False
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
        for target, (counts, differences) in zip(sys.argv[1:], pool.map(lambda target: compare(target, text), sys.argv[1:])):
            print(target, counts)
            print("\n".join(differences[:20]), end="\n" if differences else "")
            failed |= bool(differences)
    sys.exit(failed)


main()
