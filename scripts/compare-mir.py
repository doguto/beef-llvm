#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Runs machine passes with bllc and compares the results with upstream's llc.

usage: compare-mir.py [--update] [--show] <expectation file>

The expectation file starts with settings:
  glob <pattern>    input files with machine IR, relative to llvm/test
  run <passes>      run these passes, separated by commas, maybe followed by options, on every file
  lines <passes>    run what the RUN lines of each file say, if that is one of these passes, separated by spaces
  from <pattern>    files with LLVM IR, relative to llvm/test, from which upstream makes machine IR:
  before <pass>     the input is the machine IR upstream has before this pass at -O2, and
  after <pass>      the input is the machine IR upstream has after this pass
                    the last one of "run" may be like print<live-intervals>, which prints an analysis instead of the machine IR
  range <first> <end> <passes>
                    like "before <first>" and "run <passes>", but upstream runs all of its passes from the first one up to the end, which is needed
                    for passes that upstream cannot run on their own
  level <option>    -O0 instead of -O2 for "before" and "after"
  every <n>         take only one of n files of "from"
The rest lists every file whose result is not the same as upstream's: "<result> <path>". The check fails when the results
differ from the list in either direction; --update rewrites it, --show prints the differences of the files. Results:
  unsupported  bllc names something it does not support yet
  reject       bllc reports an error, upstream does not
  accept       upstream reports an error, bllc does not
  diff         the texts differ
  crash        bllc ended in another way
Files that upstream cannot make machine IR from, and those without a RUN line that can be run, are counted as "skipped".
"""
import collections
import concurrent.futures
import difflib
import glob
import hashlib
import importlib.util
import json
import os
import pathlib
import re
import shlex
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("compare_ir", ROOT / "scripts/compare-ir.py")
ir = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ir)

SEVERITY = ["same", "unsupported", "accept", "diff", "reject", "crash"]
# Options that both programs take.
SHARED = re.compile("-(simplify-mir|verify-machineinstrs|emit-call-site-info|emit-callgraph-section|mcpu=.*|mattr=.*|mtriple=.*)$")
# Options of llc that do not change the output.
HARMLESS = {"-o", "-", "<", "%s", "-O2", "2>&1", "-x", "mir", "--"}


def oracle(data, options):
    """Exit code, output and messages of llc. Kept on disk, as upstream never changes."""
    path = ir.CACHE / hashlib.sha256(" ".join(options).encode() + b"\0" + data).hexdigest()
    if path.exists():
        return json.loads(path.read_text())
    result = ir.run([ir.ORACLE / "llc", *([] if "-o" in options else ["-o", "-"]), *options], data, timeout=900)
    if result[0] == "timeout":
        raise RuntimeError("llc took too long: " + " ".join(options))
    ir.CACHE.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(".%d" % os.getpid())
    temporary.write_text(json.dumps(result))
    temporary.replace(path)
    return result


def analysis(data, options):
    """What the last pass, whose name is like print<...>, prints about the functions, without the functions themselves."""
    *passes, printer = options[0][len("-run-pass="):].split(",")
    if passes:
        code, text, messages = oracle(data, ["-run-pass=" + ",".join(passes)] + options[1:])
        if code != 0:
            return code, text, messages
        data = text.encode("latin1")
    code, _, text = oracle(data, ["-passes=" + printer, *options[1:], "-o", os.devnull])
    return code, re.sub("(?ms)^[*]+ MACHINEINSTRS [*]+$.*?^# End machine code for function .*?[.]\n\n", "", text), text


def normalize(text):
    """Upstream prints the address of metadata that has no number, and lists the nodes of a function in the order of a hash table."""
    text = re.sub("(?m)(?<=^machineMetadataNodes:\n)(  - .*\n)+", lambda match: "".join(sorted(match[0].splitlines(True))), text)
    return re.sub("<(0x[0-9a-f]+|[0-9]+)>", "<badref>", ir.normalize(text))


def commands(data, passes):
    """The options in RUN lines that run one of the passes and need nothing that bllc lacks."""
    text = re.sub(r"\\\n[;#]\s*RUN:\s*", " ", data.decode("latin1"))
    found = []
    for line in re.findall(r"^[;#]\s*RUN:\s*(.*)$", text, re.M):
        try:
            words = shlex.split(re.split(r"\||&&", re.sub(r"2>&1|(?<=<)(?=%s)| -o %t\S*", " ", line))[0])
        except ValueError:
            continue
        if words[:1] == ["not"]:
            words = words[1:]
        if words[:1] != ["llc"]:
            continue
        chosen, options, iterator = [], [], iter(words[1:])
        for word in iterator:
            word = re.sub("^--(?=.)", "-", word)
            if word in ("-run-pass", "-mtriple", "-mcpu", "-mattr", "-march"):
                word += "=" + next(iterator, "")
            if word.startswith("-run-pass="):
                chosen += word[10:].split(",")
            elif SHARED.match(word):
                options.append(word)
            elif word not in HARMLESS and word != "-march=x86-64":
                break
        else:
            command = ["-run-pass=" + ",".join(chosen)] + options
            if chosen and set(chosen) <= set(passes) and command not in found:
                found.append(command)
    return found


def cases(path, settings):
    """Pairs of machine IR and the options to run it with."""
    if path.startswith("git:"):
        data = subprocess.run(["git", "-C", ir.TOOLCHAIN / "llvm-project", "cat-file", "blob", "HEAD:llvm/test/" + path[4:]], capture_output=True, check=True).stdout
    else:
        data = pathlib.Path(path).read_bytes()
    if path.endswith(".mir"):
        found = [run.split() for run in settings["run"]]
        found = [["-run-pass=" + words[0]] + words[1:] for words in found] + commands(data, " ".join(settings["lines"]).split())
        return [(data, options) for options in found]
    stop = ["-stop-before=" + name for name in settings["before"]] + ["-stop-after=" + name for name in settings["after"]]
    found = []
    for option in stop:
        code, text, _ = oracle(data, [option] + settings["level"])
        if code == 0 and text.startswith("---"):
            found += [(text.encode("latin1"), ["-run-pass=" + run.split()[0]] + run.split()[1:]) for run in settings["run"]]
    for first, end, passes in map(str.split, settings["range"]):
        code, text, _ = oracle(data, ["-stop-before=" + first])
        if code == 0 and text.startswith("---"):
            found.append((text.encode("latin1"), ["-run-pass=" + passes, "-start-before=" + first, "-stop-before=" + end]))
    return found


def compare(path, settings, show):
    worst = "skipped"
    report = []
    for data, options in cases(path, settings):
        upstream = options[1:] if options[1:] and options[1].startswith("-start-before=") else options
        options = options[:1] if upstream is not options else options
        code, want, messages = (analysis if "print<" in options[0] else oracle)(data, upstream + ["-x=mir"])
        ours = ir.run([ir.BLLC, "-x=mir", "-o", "-", *options, "-"], data)
        if ours[0] == 1:
            result = "unsupported" if "not supported yet" in ours[2] else "same" if code != 0 else "reject"
            report.append(ours[2] if result != "same" else "")
        elif ours[0] != 0:
            result = "crash"
            report.append("%s\n%s" % (ours[0], ours[2][-1500:]))
        elif code != 0:
            result = "accept"
            report.append(messages[:1500])
        else:
            want, got = normalize(want), normalize(ours[1])
            result = "same" if want == got else "diff"
            if result == "diff":
                report.extend(difflib.unified_diff(want.split("\n"), got.split("\n"), "upstream", "bllc", lineterm=""))
        if result != "same":
            report.append("--- %s with %s" % (result, " ".join(options)))
        worst = result if worst == "skipped" else max(worst, result, key=SEVERITY.index)
    if show and worst not in ("same", "skipped"):
        print("\n".join(["=== " + path] + report), flush=True)
    return worst


def find(pattern):
    """Files on disk, or else in the history of the clone, which may lack some folders."""
    if files := glob.glob(ir.TESTS + pattern, recursive=True):
        return files
    folder, name = pattern.rsplit("/", 1)
    names = subprocess.run(["git", "-C", ir.TOOLCHAIN / "llvm-project", "ls-tree", "--name-only", "HEAD", "llvm/test/" + folder + "/"], capture_output=True, text=True, check=True).stdout.split()
    return ["git:" + file[10:] for file in names if glob.fnmatch.fnmatch(file, "*/" + name)]


def main():
    expectation = pathlib.Path(sys.argv[-1])
    settings = {key: [] for key in ("glob", "run", "lines", "from", "before", "after", "range", "every", "level")}
    header, expected = [], set()
    for line in expectation.read_text().splitlines():
        key, _, value = line.partition(" ")
        if key in settings:
            header.append(line)
            settings[key].append(value)
        elif line:
            expected.add(line)
    files = sorted({file for pattern in settings["glob"] for file in find(pattern)})
    files += sorted({file for pattern in settings["from"] for file in find(pattern)})[::int((settings["every"] or ["1"])[0])]
    assert files
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as executor:
        results = list(executor.map(lambda file: compare(file, settings, "--show" in sys.argv), files))
    names = [file[4:] if file.startswith("git:") else file[len(ir.TESTS):] for file in files]
    actual = {"%s %s" % (result, name) for result, name in zip(results, names) if result not in ("same", "skipped")}
    print(expectation.name, dict(collections.Counter(results)))
    if "--update" in sys.argv:
        expectation.write_text("\n".join(header + sorted(actual)) + "\n")
        return 0
    for line in sorted(expected - actual):
        print("no longer:", line)
    for line in sorted(actual - expected):
        print("unexpected:", line)
    return int(actual != expected or "same" not in results)


if __name__ == "__main__":
    sys.exit(main())
