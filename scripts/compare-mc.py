#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Checks bllc as an assembler against upstream's llvm-mc on the RUN lines of upstream's tests for x86-64 ELF.

usage: compare-mc.py [--update] <expectation file> [--show]

The first line of the expectation file, "from <directory>...", names the tests. With "windows" in place of "from" the RUN
lines are those for Windows on x86, each with assembly and an object as output. The others are RUN lines with another result, as
"<result> <file> <options>":
  diff    the output is another one
  reject  bllc fails, but llvm-mc does not
  accept  llvm-mc fails, but bllc does not
  errors  both fail, but not for the same lines of the source
--show prints what bllc says about each.
"""
import collections
import concurrent.futures
import os
import pathlib
import re
import shlex
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
TOOLCHAIN = pathlib.Path(os.environ.get("BEEF_LLVM_TOOLCHAIN", ROOT / ".toolchain"))
MC = os.environ.get("ORACLE", str(TOOLCHAIN / "llvm/bin")) + "/llvm-mc"
BLLC = os.environ.get("BLLC", str(ROOT / "build/Release_Linux64/bllc/bllc"))
TESTS = TOOLCHAIN / "llvm-project/llvm/test"
SEPARATE = re.compile(r"-(triple|mcpu|mattr|filetype|I|defsym|dwarf-version)$")
PART = re.compile(r"^(?:\.|//|#|;|/)*--- (\S+).*\n", re.M)


def parts(text):
    """The files that split-file makes of a test."""
    pieces = PART.split(text)
    return dict(zip(pieces[1::2], pieces[2::2])) if "split-file" in text else {}


def run_lines(path, is_windows):
    """The input and options of every call of llvm-mc."""
    text = path.read_text(errors="replace")
    pieces = parts(text)
    found = []
    for line in re.findall(r"RUN:(.*)", re.sub(r"\\\n[#/;\s]*RUN:", "", text)):
        for command in re.split(r"\|\|?|&&", line):
            call = re.match(r"\s*(?:not )?(?:--crash )?llvm-mc\b(.*)", command)
            if not call or "disassemble" in call[1]:
                continue
            try:
                args = shlex.split(re.sub(r"2>&1|>\s*\S+|2>\s*\S+|<", "", call[1]).replace("%t/", ""))
            except ValueError:
                continue
            options, triple, source, i = [], "x86_64-unknown-linux-gnu", None, 0
            while i < len(args):
                arg = args[i]
                i += 1
                if arg == "-o":
                    i += 1
                elif arg == "%s" or arg in pieces:
                    source = arg
                elif arg != "-" and arg != "-filetype=asm":
                    if arg.startswith("-"):
                        arg = "-" + arg.lstrip("-")
                    if SEPARATE.match(arg) and i < len(args):
                        arg += "=" + args[i]
                        i += 1
                    if arg.startswith("-triple="):
                        triple = arg[8:]
                    else:
                        options.append(arg)
            if source is None:
                continue
            if is_windows:
                if not re.match("(x86_64|i[3-6]86).*(win32|windows|mingw|coff|uefi)", triple) or triple.endswith(("macho", "elf")):
                    continue
                options = ["-triple=" + triple] + [option for option in options if "filetype" not in option]
            elif not triple.startswith("x86_64") or re.search("win|darwin|apple|macos|coff|x32|macho|uefi", triple):
                continue
            if any(re.search("%(?![pS])", option) for option in options):
                continue
            for kind in (["-filetype=obj"], []) if is_windows else ([],):
                run = (source, triple, options + kind)
                if run not in found:
                    found.append(run)
    return found


def lines_with_errors(output):
    # How often each is repeated depends on the number of steps that layout takes.
    return list(dict.fromkeys(re.findall(r"^(?!.*warning: |.*note: )[^\n]*?:(\d+):\d+: ", output, re.M)))


def compare(job):
    name, (source, triple, options) = job
    path = TESTS / name
    with tempfile.TemporaryDirectory() as directory:
        for part, text in parts(path.read_text(errors="replace")).items():
            target = pathlib.Path(directory, "in", part)
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(text)
        os.makedirs(directory + "/in", exist_ok=True)
        options = [re.sub("%[pS]", str(path.parent), option) for option in options]
        text = [] if any("filetype" in option for option in options) else ["-filetype=asm"]
        results = []
        options = [option for option in options if not option.startswith("-triple=")]
        for command in ([MC, "-triple=" + triple, *options], [BLLC, "-mtriple=" + triple, *options, *text]):
            output = f"{directory}/{len(results)}"
            try:
                run = subprocess.run([*command, str(path) if source == "%s" else source, "-o", output], capture_output=True, text=True, errors="replace",
                                     stdin=subprocess.DEVNULL, timeout=120, cwd=directory + "/in")
            except subprocess.TimeoutExpired:
                return "diff", "timeout of " + command[0]
            data = pathlib.Path(output).read_bytes() if os.path.exists(output) else b""
            results.append((run.returncode, data, run.stderr))
    (expected_code, expected, expected_errors), (code, actual, errors) = results
    if expected_code == 0:
        return "reject" if code != 0 else "same" if actual == expected else "diff", errors
    if code == 0:
        return "accept", expected_errors
    if lines_with_errors(expected_errors) == lines_with_errors(errors):
        return "both fail", ""
    return "errors", f"{' '.join(lines_with_errors(expected_errors))} instead of {errors}"


def main():
    args = sys.argv[1:]
    update, show = "--update" in args, "--show" in args
    args = [arg for arg in args if not arg.startswith("--")]
    if len(args) != 1:
        sys.exit(__doc__)
    path = pathlib.Path(args[0])
    head, *known = path.read_text().splitlines()
    names = sorted(str(file.relative_to(TESTS)) for directory in head.split()[1:] for file in (TESTS / directory).rglob("*.s"))
    jobs = [(name, run) for name in names for run in run_lines(TESTS / name, head.startswith("windows"))]
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
        results = list(pool.map(compare, jobs))
    lines = set()
    for (name, (source, triple, options)), (result, message) in zip(jobs, results):
        if result in ("same", "both fail"):
            continue
        line = " ".join([result, name, *([source] if source != "%s" else []), shlex.join(options)]).strip()
        lines.add(line)
        if show:
            print(line, "::", " ".join(message.split())[:300])
    print(path.name, dict(collections.Counter(result for result, _ in results)))
    if update:
        path.write_text("\n".join([head, *sorted(lines)]) + "\n")
        return 0
    for line in sorted(set(known) - lines):
        print("no longer:", line)
    for line in sorted(lines - set(known)):
        print("unexpected:", line)
    return set(known) != lines


if __name__ == "__main__":
    sys.exit(main())
