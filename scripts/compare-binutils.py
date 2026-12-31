#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Checks that a tool prints the same as upstream's tool does, byte for byte, for the same files.

usage: compare-binutils.py [--update | --show <text>] <expectation file>

The expectation file starts with settings:
  tool <name> <upstream's name>   the tools; $BIN or build/Release_Linux64/<name> holds the first one
  options <arguments>             may be repeated: all inputs go through all sets of options
  files <pattern>                 ELF files and archives in llvm/test
  assemble <pattern>              the objects that the RUN lines of these files in llvm/test make with llvm-mc or llc
  every <n>                       takes only every n-th object of the assemble line before it
  toolchain <pattern>             files in the toolchain
  damage <count> <seed>           adds damaged copies of random inputs from above, smaller than 64 KB
  damage-debug <count> <seed>     the same, but most of the damage is in sections with debug information
It goes on with every result that is not the same: "<result> <input> [<number of the options>]". The check fails when the
results differ from the list in either direction; --update rewrites it, and --show prints the differences for the inputs
whose name contains the text. Results:
  unsupported  our tool says that it does not support something
  output       standard output differs
  messages     standard error differs
  status       only the exit status differs
  upstream     upstream's tool crashed, and ours did not
  crash        our tool crashed, took too long or exceeded the limits
  skipped      upstream's tool exceeded the limits for memory or output, so that there is nothing to compare with
"""
import collections
import concurrent.futures
import difflib
import glob
import hashlib
import json
import os
import pathlib
import random
import re
import shlex
import signal
import struct
import subprocess
import sys
import tempfile

import upstream_tests

ROOT = upstream_tests.ROOT
ORACLE = upstream_tests.TOOLCHAIN / "llvm/bin"
CACHE = ROOT / "build/oracle-cache"
# Damaged files make the tools ask for any amount of memory, which other processes on the machine need too.
WORKERS = 2
MEMORY = 2 << 30
OUTPUT = 50 << 20
LIMITS = ["prlimit", f"--as={MEMORY}", f"--fsize={OUTPUT}", "--core=0"]
SETTINGS = ("tool", "options", "files", "assemble", "every", "toolchain", "damage", "damage-debug")


def cached(kind, parts, compute):
    """The bytes that compute returns, kept between runs."""
    digest = hashlib.sha256()
    for part in parts:
        digest.update(b"%d:" % len(part) + part)
    path = CACHE / f"{kind}-{digest.hexdigest()}"
    try:
        return path.read_bytes()
    except FileNotFoundError:
        data = compute()
        CACHE.mkdir(parents=True, exist_ok=True)
        temporary = path.with_suffix(".%d.%d" % (os.getpid(), random.getrandbits(40)))
        temporary.write_bytes(data)
        temporary.replace(path)
        return data


def assemblies(path):
    """The commands in RUN lines that make objects, as (tool, arguments)."""
    text = (upstream_tests.FILES / path).read_text(errors="replace")
    text = re.sub(r"\\\n\s*(?:#|//|;|@|!)*\s*RUN:", " ", text)
    folder = str((upstream_tests.FILES / path).parent)
    for line in re.findall(r"RUN:(.*)", text):
        command = re.search(r"(?:^|\s)(llvm-mc|llc|%llc_dwarf)\s([^|&;]*)", line)
        if not command or "filetype=obj" not in command[2] and "filetype obj" not in command[2]:
            continue
        try:
            words = shlex.split(command[2].replace("%s", "").replace("%S", folder).replace("%p", folder))
        except ValueError:
            continue
        arguments = []
        skip = False
        for word in words:
            if skip:
                skip = False
            elif word in ("-o", ">", "2>", "-split-dwarf-output", "--split-dwarf-file"):
                skip = True
            elif word not in ("<", "-") and not re.match(r"2?>|--?split-dwarf", word) and "%" not in word:
                arguments.append(word)
        yield command[1].replace("%llc_dwarf", "llc"), arguments


def assemble(path):
    results = []
    source = upstream_tests.FILES / path
    for number, (tool, arguments) in enumerate(assemblies(path)):
        def run():
            process = subprocess.run(LIMITS + [ORACLE / tool] + arguments + [source, "-o", "-"], capture_output=True, cwd=source.parent, timeout=60)
            return b"" if process.returncode else process.stdout
        data = cached("object", [tool.encode(), "\0".join(arguments).encode(), source.read_bytes()], run)
        if data[:4] == b"\x7fELF":
            results.append((path + (f":{number}" if number else ""), data))
    return results


def debug_sections(data):
    """The (offset, size) of the sections with debug information in an ELF file."""
    order = "<" if data[5] == 1 else ">"
    wide = data[4] == 2
    try:
        table, = struct.unpack_from(order + ("Q" if wide else "I"), data, 40 if wide else 32)
        size, count, names = struct.unpack_from(order + "3H", data, 58 if wide else 46)
        rows = [struct.unpack_from(order + ("IIQQQQ" if wide else "IIIIII"), data, table + i * size) for i in range(count)]
    except struct.error:
        return []
    start = rows[names][4] if names < count else 0
    return [(offset, length) for name, _, _, _, offset, length in rows
            if length and data[start + name:].startswith((b".debug_", b".eh_frame", b".gdb_index", b".apple_"))]


def damage(name, data, source, only_debug=False):
    """Changes some bytes or numbers, most often in the headers."""
    data = bytearray(data)
    order = "<" if data[5] == 1 else ">"
    ranges = []
    if data[:4] == b"\x7fELF" and len(data) >= 64:
        if data[4] == 2:
            segments, sections = struct.unpack_from(order + "QQ", data, 32)
            sizes = struct.unpack_from(order + "4H", data, 54)
        else:
            segments, sections = struct.unpack_from(order + "II", data, 28)
            sizes = struct.unpack_from(order + "4H", data, 42)
        ranges = [(16, 48), (sections, sizes[2] * sizes[3]), (sections, sizes[2] * sizes[3]), (segments, sizes[0] * sizes[1])]
    if only_debug:
        ranges = debug_sections(data)
    for _ in range(source.choice([1, 1, 1, 2, 4])):
        start, length = source.choice(ranges) if ranges and source.random() < (0.95 if only_debug else 0.6) else (0, len(data))
        if length <= 0 or start >= len(data):
            start, length = 0, len(data)
        place = min(start + source.randrange(length), len(data) - 1)
        kind = source.random()
        if kind < 0.4:
            data[place] = source.randrange(256)
        elif kind < 0.6:
            data[place] ^= 1 << source.randrange(8)
        elif kind < 0.7:
            data[place] = source.choice([0, 255, 1, 127, 128])
        else:
            width = source.choice([2, 4, 8])
            place &= ~(width - 1)
            value = source.choice([0, 1, len(data), len(data) - 1, 2 ** (8 * width) - 1, 2 ** (8 * width - 1), source.randrange(len(data)),
                                   source.randrange(2 ** (8 * width)), place])
            data[place:place + width] = (value % 2 ** (8 * width)).to_bytes(width, "little" if order == "<" else "big")
    if source.random() < 0.05:
        del data[source.randrange(len(data)):]
    return bytes(data)


def inputs(settings, executor):
    """(name, data, path for thin archives, which are not read from standard input)"""
    result = []
    for index, (key, value) in enumerate(settings):
        if key in ("files", "toolchain"):
            if key == "files":
                paths = [(path, upstream_tests.FILES / path) for path in upstream_tests.files([value])]
            else:
                paths = [(os.path.relpath(path, upstream_tests.TOOLCHAIN), pathlib.Path(path))
                         for path in sorted(glob.glob(str(upstream_tests.TOOLCHAIN / value)))]
            for name, path in paths:
                data = path.read_bytes()
                if data[:4] == b"\x7fELF" or data[:8] in (b"!<arch>\n", b"!<thin>\n"):
                    result.append((name, data, path if data[:8] == b"!<thin>\n" else None))
        elif key == "assemble":
            paths = upstream_tests.files([value])
            if settings[index + 1][0] == "every":
                paths = paths[::int(settings[index + 1][1])]
            result += [(name, data, None) for made in executor.map(assemble, paths) for name, data in made]
        elif key in ("damage", "damage-debug"):
            count, seed = map(int, value.split())
            source = random.Random(seed)
            small = [item for item in result if 64 <= len(item[1]) < 65536 and not item[2]]
            if key == "damage-debug":
                small = [item for item in small if item[1][:4] == b"\x7fELF" and debug_sections(item[1])]
            for number in range(count):
                name, data, _ = source.choice(small)
                result.append((f"damaged-{seed}-{number}:{name}", damage(name, data, source, key == "damage-debug"), None))
    return result


def run(tool, arguments, data, path):
    """(status, standard output, standard error), where the status can be "crash", "timeout" or "limit"."""
    with tempfile.TemporaryFile() as output, tempfile.TemporaryFile() as errors:
        try:
            process = subprocess.run(LIMITS + [tool] + arguments + ["-" if path is None else path.name], input=data, stdout=output, stderr=errors,
                                     timeout=60, cwd=path.parent if path else None)
        except subprocess.TimeoutExpired:
            return "timeout", "", ""
        texts = []
        for file in (output, errors):
            file.seek(0)
            texts.append(file.read())
    output, errors = texts
    status = process.returncode
    if status == -signal.SIGXFSZ or max(map(len, texts)) >= OUTPUT or status and re.search(rb"out of memory|bad_alloc|length_error|OutOfMemory", errors[-4096:]):
        return "limit", "", ""
    # Upstream's tool prints an address of its own instead of a file offset for tables that do not exist.
    output = re.sub(rb"offset 0xffff[0-9a-f]{12} contains", b"offset 0x0 contains", output).decode("latin1")
    errors = errors.replace(str(tool).encode(), b"tool").decode("latin1")
    if status < 0 or "FATAL APPLICATION ERROR" in errors or "PLEASE submit a bug report" in errors:
        status = "crash"
    return status, output, errors


def compare(job):
    tool, reference, arguments, (_, data, path) = job
    parts = [reference.encode(), "\0".join(arguments).encode(), str(path or "").encode(), data]
    expected = json.loads(cached("limited", parts, lambda: json.dumps(run(ORACLE / reference, arguments, data, path)).encode()))
    if expected[0] == "limit":
        return "skipped", None, None
    actual = run(tool, arguments, data, path)
    if list(actual) == expected:
        return "same", None, None
    if actual[0] == "timeout" and expected[0] == "timeout":
        return "same", None, None
    if actual[0] in ("crash", "timeout", "limit"):
        result = "crash"
    elif expected[0] in ("crash", "timeout"):
        result = "upstream"
    elif "not supported" in actual[2] and "not supported" not in expected[2]:
        result = "unsupported"
    else:
        result = "output" if actual[1] != expected[1] else "messages" if actual[2] != expected[2] else "status"
    return result, expected, actual


def differences(expected, actual, limit):
    lines = []
    for index, name in ((1, "stdout"), (2, "stderr")):
        if expected[index] != actual[index]:
            lines += [name + ":"] + list(difflib.unified_diff(expected[index][:1 << 20].split("\n"), actual[index][:1 << 20].split("\n"), "want", "got",
                                                             lineterm="", n=0))[2:limit]
    return "\n".join("    " + line[:240] for line in lines + [f"status: {expected[0]} {actual[0]}"])


def main():
    show = sys.argv[2] if sys.argv[1] == "--show" else None
    expectation = pathlib.Path(sys.argv[-1])
    lines = expectation.read_text().splitlines()
    settings = [line.partition(" ")[::2] for line in lines if line.partition(" ")[0] in SETTINGS]
    header = lines[:len(settings)]
    expected = set(lines[len(settings):])
    name, reference = dict(settings)["tool"].split()
    tool = os.path.join(os.environ.get("BIN", str(ROOT / "build/Release_Linux64" / name)), name)
    options = [value.split() for key, value in settings if key == "options"]
    with concurrent.futures.ThreadPoolExecutor(WORKERS) as executor:
        items = inputs(settings, executor)
        jobs = [(tool, reference, arguments, item) for item in items if show is None or show in item[0] for arguments in options]
        assert jobs
        results = list(executor.map(compare, jobs))
    actual = {}
    for (_, _, arguments, item), (result, want, got) in zip(jobs, results):
        if result != "same":
            actual[f"{result} {item[0]} [{options.index(arguments)}]"] = (want, got)
    print(expectation.name, len(items), "inputs", dict(collections.Counter(result for result, _, _ in results)))
    if show is not None:
        for line, (want, got) in actual.items():
            print(line + "\n" + (differences(want, got, 60) if want else ""))
        return 0
    if sys.argv[1] == "--update":
        expectation.write_text("\n".join(header + sorted(actual)) + "\n")
        return 0
    for line in sorted(expected - set(actual)):
        print("no longer:", line)
    for line in sorted(set(actual) - expected)[:50]:
        print("unexpected:", line + "\n" + (differences(*actual[line], 12) if actual[line][0] else ""))
    return int(set(actual) != expected)


if __name__ == "__main__":
    sys.exit(main())
