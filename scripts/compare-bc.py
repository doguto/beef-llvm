#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Compares the bitcode reader and writer with upstream's on .ll files.

usage: compare-bc.py [--update] <expectation file>

Every file is assembled by upstream's llvm-as. bllc has to write the same bytes for the .ll file, and to print the bitcode
as llvm-dis does. Not compared is the optional symbol table for linkers, which bllc leaves out: the SYMTAB block and the
strings it adds at the end of the STRTAB block. Files that upstream or bllc's .ll parser rejects are skipped; the latter are listed for compare-ir.py.

The expectation file starts with comments and "glob <pattern>" lines, relative to llvm/test. The rest lists every file with another
result: "<result> <path>". The check fails when the results differ from the list in either direction; --update rewrites it.
Results, joined by "+" when there are several:
  write-unsupported  bllc names something it cannot write yet
  write-bytes        other bytes, but llvm-dis prints the same text for both
  write-text         llvm-dis prints something else, or rejects the file
  write-orders       other bytes with -preserve-bc-uselistorder
  write-crash        bllc failed in another way
  read-unsupported   bllc names something it cannot read yet
  read-reject        bllc reports an error
  read-text          bllc prints something else than llvm-dis
  read-crash         bllc failed in another way
"""
import collections
import concurrent.futures
import glob
import hashlib
import importlib.util
import os
import pathlib
import struct
import subprocess
import sys
import threading

ROOT = pathlib.Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("compare_ir", ROOT / "scripts/compare-ir.py")
ir = importlib.util.module_from_spec(spec)
sys.dont_write_bytecode = True
spec.loader.exec_module(ir)


def run(command, data, seconds=60, prepare=None):
    try:
        result = subprocess.run(command, input=data, capture_output=True, timeout=seconds, preexec_fn=prepare)
    except subprocess.TimeoutExpired:
        return "timeout", b"", ""
    error = result.stderr.decode("latin1")
    # Beef's runtime exits with 1 after a failed check.
    return -1 if "FATAL APPLICATION ERROR" in error else result.returncode, result.stdout, error


def disassemble(bitcode):
    """What llvm-dis prints, None if it rejects the file, or "crash". Kept on disk."""
    path = ir.CACHE / ("text-" + hashlib.sha256(bitcode).hexdigest())
    if not path.exists():
        code, text, _ = run([ir.ORACLE / "llvm-dis"], bitcode)
        ir.CACHE.mkdir(parents=True, exist_ok=True)
        temporary = path.with_suffix(".%d-%d" % (os.getpid(), threading.get_ident()))
        temporary.write_bytes(b"+" + text if code == 0 else b"-" if code == 1 else b"!")
        temporary.replace(path)
    text = path.read_bytes()
    return text[1:].decode("latin1") if text[:1] == b"+" else {b"-": None, b"!": "crash"}[text[:1]]


def assemble(data, orders=False):
    """What upstream writes, with use-list orders on request. Kept on disk. There are up to three right answers, as the tools
    differ in when they drop debug info of another version or that does not verify."""
    for name, command in ("as", ["llvm-as"]), ("as-unverified", ["llvm-as", "-disable-verify"]), ("opt", ["opt", "-disable-verify"]):
        path = ir.CACHE / ("%s%d-%s" % (name, orders, hashlib.sha256(data).hexdigest()))
        if not path.exists():
            code, bitcode, _ = run([ir.ORACLE / command[0], *command[1:], "-preserve-bc-uselistorder=%d" % orders, "-o", "-"], data)
            ir.CACHE.mkdir(parents=True, exist_ok=True)
            temporary = path.with_suffix(".%d-%d" % (os.getpid(), threading.get_ident()))
            temporary.write_bytes(bitcode if code == 0 else b"")
            temporary.replace(path)
        if bitcode := path.read_bytes():
            yield bitcode


def split(bitcode):
    """The wrapper header without its size field, the blocks but for STRTAB and SYMTAB, and the contents of STRTAB."""
    header = b""
    if bitcode[:4] == bytes.fromhex("dec0170b"):
        offset, size = struct.unpack("<II", bitcode[8:16])
        header = bitcode[:12] + bitcode[16:20]
        bitcode = bitcode[offset:offset + size]
    assert bitcode[:4] == bytes.fromhex("4243c0de")
    others, strings, position = [], b"", 4
    while position < len(bitcode):
        # ENTER_SUBBLOCK in 2 bits, then the id and the abbreviation width as VBR 8 and 4.
        word, size = struct.unpack("<II", bitcode[position:position + 8])
        assert word & 3 == 1
        block = (word >> 2) & 0xFF
        content = bitcode[position:position + 8 + size * 4]
        position += len(content)
        if block == 23:
            strings = content
        elif block != 25:
            others.append(content)
    # The table is the only record: an abbreviation of 24 bits, its use in 3 bits, a VBR 6 length, the bytes.
    if strings:
        bits, shift, length, chunk = int.from_bytes(strings[8:24], "little"), 3 + 5 + 1 + 8 + 4 + 3, 0, 0
        while True:
            value = bits >> shift & 63
            length |= (value & 31) << chunk
            shift, chunk = shift + 6, chunk + 5
            if value < 32:
                break
        start = 8 + (shift + 31) // 32 * 4
        strings = strings[start:start + length]
    return header, others, strings


def is_same(output, bitcode):
    header, blocks, strings = split(output)
    header2, blocks2, strings2 = split(bitcode)
    return header == header2 and blocks == blocks2 and strings2.startswith(strings)


unparsed = set()


def check_writer(data, text, orders):
    code, output, error = run([ir.BLLC, "-emit-bc", "-disable-verify", *["-preserve-bc-uselistorder"][:orders], "-o", "-"], data)
    if code == 1:
        if "not supported yet" in error and "writing" in error:
            return "write-unsupported"
        unparsed.add(data)
        return None
    if code != 0:
        return "write-crash"
    if any(is_same(output, bitcode) for bitcode in assemble(data, orders)):
        return "same"
    if orders:
        return "write-orders"
    other = disassemble(output)
    return "write-bytes" if other is not None and text is not None and ir.normalize(other) == ir.normalize(text) else "write-text"


def check_reader(bitcode, text):
    code, output, error = run([ir.BLLC, "-emit-llvm", "-disable-verify"], bitcode)
    if code == 1:
        if text in (None, "crash"):
            return "same"
        return "read-unsupported" if "not supported yet" in error else "read-reject"
    if code != 0:
        return "read-crash"
    if text == "crash":
        # Some invalid modules get this far. Any error or text will do.
        return "same"
    if text is None:
        return "read-text"
    return "same" if ir.normalize(output.decode("latin1")) == ir.normalize(text) else "read-text"


def compare(path):
    data = pathlib.Path(path).read_bytes()
    bitcode = next(assemble(data), None)
    if not bitcode:
        return "skipped"
    text = disassemble(bitcode)
    results = check_writer(data, text, False), check_writer(data, text, True), check_reader(bitcode, text)
    return "+".join(result for result in results if result not in (None, "same")) or "same"


def main():
    update = sys.argv[1] == "--update"
    expectation = pathlib.Path(sys.argv[-1])
    lines = expectation.read_text().splitlines()
    header = [line for line in lines if line.startswith(("glob ", "#"))]
    patterns = [line for line in header if line.startswith("glob ")]
    expected = set(filter(None, lines)) - set(header)
    files = sorted({file for pattern in patterns for file in glob.glob(ir.TESTS + pattern[5:], recursive=True)})
    assert files
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as executor:
        results = list(executor.map(compare, files))
    actual = {"%s %s" % (result, file[len(ir.TESTS):]) for result, file in zip(results, files) if result not in ("same", "skipped")}
    print(expectation.name, dict(collections.Counter(results)), "nothing written for %d that do not parse" % len(unparsed))
    if update:
        expectation.write_text("\n".join(header + sorted(actual)) + "\n")
        return 0
    for line in sorted(expected - actual):
        print("no longer:", line)
    for line in sorted(actual - expected):
        print("unexpected:", line)
    return int(actual != expected)


if __name__ == "__main__":
    sys.exit(main())
