#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Runs pass pipelines with bllc and compares the results with upstream's opt.

usage: compare-passes.py [--update] [--show] <expectation file>

The expectation file starts with settings:
  glob <pattern>    input files, relative to llvm/test
  every <n>         take only every n-th file, for checks that would take too long
  passes <name>...  take from the RUN lines of each file the pipelines that contain one of these passes
  pipeline <text>   run this pipeline, maybe followed by options, on every file instead
  ignore <regex>    drop these options from RUN lines: they only change the messages
  triple <regex>    leave out RUN lines with another -mtriple
  output stderr     compare what the passes print instead of the module
  varies <path>     upstream's output for this file differs from run to run, as it goes through a set of pointers: accept "diff"
  reprint yes       give upstream the module as it prints it itself: the order of uses, which passes may follow, is that of the text then
  skip <path>       leave this file out: upstream itself takes hours for it or prints hundreds of megabytes
The rest lists every file whose result is not the same as upstream's: "<result> <path>". The check fails when the results
differ from the list in either direction; --update rewrites it, --show prints the differences of the files. Results:
  unsupported  bllc names something it does not support yet
  reject       bllc reports an error, upstream does not
  diff         the texts differ
  invalid      upstream's verifier rejects the output of bllc
  crash        bllc ended in another way
Files without a RUN line that can be run this way are counted as "skipped".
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

SEVERITY = ["same", "unsupported", "diff", "reject", "invalid", "crash"]
# Options of opt that do not change the output.
HARMLESS = {"-S", "-o", "-", "<", "%s", "-disable-output", "-verify-each", "-verify-memoryssa", "-verify-dom-info", "-verify-loop-info",
            "-verify-loop-lcssa", "-enable-new-pm=1", "-disable-verify", "2>&1",
            "-simplifycfg-require-and-preserve-domtree=1", "-simplifycfg-require-and-preserve-domtree"}


# Options that both programs take.
SHARED = re.compile("-((enable-epilogue-vectorization|epilogue-vectorization-force-VF|epilogue-vectorization-minimum-VF|"
                    "vectorizer-min-trip-count|vectorize-memory-check-threshold|enable-wide-lane-mask|"
                    "vectorizer-maximize-bandwidth|enable-interleaved-mem-accesses|enable-masked-interleaved-mem-accesses|"
                    "force-target-num-scalar-regs|force-target-num-vector-regs|force-target-max-scalar-interleave|"
                    "force-target-max-vector-interleave|force-target-instruction-cost|"
                    "force-target-supports-scalable-vectors|small-loop-cost|loop-vectorize-with-block-frequency|"
                    "enable-loadstore-runtime-interleave|vectorize-num-stores-pred|enable-ind-var-reg-heur|"
                    "enable-cond-stores-vec|max-nested-scalar-reduction-interleave|prefer-inloop-reductions|"
                    "force-ordered-reductions|prefer-predicated-reduction-select|enable-vplan-native-path|"
                    "vplan-build-stress-test|interleave-loops|force-widen-divrem-via-safe-divisor|"
                    "vectorizer-maximize-bandwidth-for-vector-calls|enable-early-exit-vectorization|"
                    "vectorizer-consider-reg-pressure|enable-if-conversion|lv-strided-pointer-ivs|hints-allow-reordering|"
                    "vectorize-scev-check-threshold|pragma-vectorize-scev-check-threshold|"
                    "enable-histogram-loop-vectorization|force-vector-width|force-vector-interleave|hoist-runtime-checks|"
                    "runtime-memory-check-threshold|prefer-predicate-over-epilogue|force-tail-folding-style|"
                    "scalable-vectorization|vector-library|max-interleave-group-factor|laa-speculate-unit-stride)(=.*)?|"
                    "cost-kind=.*|strip-global-constants|(force-specialization|funcspec-[a-z-]+)(=.*)?|enable-loop-distribute|enable-mem-access-versioning=.*|max-dependences=.*|max-forked-scev-depth=.*|runtime-check-per-loop-load-elim=.*|loop-load-elimination-scev-check-threshold=.*|"
    "aa-pipeline=.*|print-all-alias-modref-info|evaluate-aa-metadata|print-(no|may|partial|must)-aliases|"
                    "print-(no-modref|ref|mod|modref)|memssa-check-limit=.*|"
                    "scalar-evolution-(classify-expressions|max-iterations|max-arith-depth|max-cast-depth|max-add-rec-size|huge-expr-threshold)=.*|"
                    "scev-((mul|add)ops-inline|range-iter)-threshold=.*|"
                    "disable-loop-idiom-[a-z]+|use-lir-code-size-heurs=.*|loop-idiom-force-memset-pattern-intrinsic|"
                    "((pragma-)?unroll-[a-z-]+|flat-loop-tripcount-threshold|enable-peeling-for-iv|disable-advanced-peeling)(=.*)?|"
                    "(enable-lsr-phielim|lsr-[a-z-]+|stress-ivchain)(=.*)?|"
                    "force-(remove-)?attribute=.*|internalize-public-api-list=.*|(aggressive-instcombine-max-scan-instrs|(strncmp|memchr)-inline-threshold|vectorize-(loops|slp)|inline-priority-mode|module-inliner-top-priority-threshold|vector-combine-max-scan-instrs)=.*|disable-(vector-combine|binop-extract-shuffle)|"
                    "slp-[a-z0-9-]+(=.*)?|"
                    # The command line options of simplifycfg.
                    "(bonus-inst-threshold|forward-switch-cond|switch-range-to-icmp|switch-to-lookup|keep-loops|hoist-common-insts|"
                    "hoist-loads-stores-with-cond-faulting|sink-common-insts|speculate-unpredictables|phi-node-folding-threshold|"
                    "two-entry-phi-node-folding-threshold|speculate-one-expensive-inst|hoist-loads-stores-with-cond-faulting-threshold|"
                    "simplifycfg-hoist-loads-with-cond-faulting|simplifycfg-hoist-stores-with-cond-faulting|simplifycfg-hoist-common-skip-limit|"
                    "simplifycfg-merge-cond-stores|simplifycfg-merge-cond-stores-aggressively|simplifycfg-max-small-block-size|"
                    "max-jump-threading-live-blocks|disable-last-run-tracking)(=.*)?)$")
# Options of opt that change the module before the passes run, so that the input of bllc has to say it instead.
MODULE = re.compile("-(mtriple|mcpu|mattr|data-layout)=")


# Passes that only the old pass manager of opt knows, which takes each one as an option.
LEGACY = {"x86-winehstate"}


def oracle(data, pipeline, options, need_messages=False):
    """Exit code, module and messages of opt. Kept on disk, as upstream never changes. The messages are None unless some check needed them."""
    key = " ".join((pipeline,) + options)
    path = ir.CACHE / hashlib.sha256(key.encode() + b"\0" + data).hexdigest()
    if path.exists():
        result = json.loads(path.read_text())
        if result[0] != "timeout" and not (need_messages and result[2] is None):
            return result
    # A busy machine can take long. Without an answer from upstream there is nothing to compare with.
    result = (ir.run if need_messages else ir.run_with_tail)([ir.ORACLE / "opt", "-S", "-o", "-", *(["-" + name for name in pipeline.split(",")] if set(pipeline.split(",")) & LEGACY else ["-passes=" + pipeline]), *options], data, timeout=1800)
    if result[0] == "timeout":
        raise RuntimeError("opt took too long: " + key)
    if not need_messages:
        result = (result[0], result[1], None)
    ir.CACHE.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(".%d" % os.getpid())
    temporary.write_text(json.dumps(result))
    temporary.replace(path)
    return result


def pipelines(data, names, triples, ignored=()):
    """The pipelines in RUN lines that contain one of the passes and need no option that bllc lacks, each with its options.
    If there are patterns for triples, a -mtriple option has to match one."""
    text = re.sub(r"\\\n[;#]\s*RUN:\s*", " ", data.decode("latin1"))
    found = []
    for line in re.findall(r"^[;#]\s*RUN:\s*(.*)$", text, re.M):
        try:
            line = re.sub(r"2>&1| -o %t| -p(?= )|(?<=<)(?=%s)", lambda match: {" -p": " -p=", "": " "}.get(match[0], ""), line).replace("-p= ", "-p=")
            words = shlex.split(re.split(r"\||&&", line)[0])
        except ValueError:
            continue
        if not words or words[0] != "opt":
            continue
        chosen, options = None, []
        for word in words[1:]:
            word = re.sub("^--", "-", word)
            if word.startswith(("-passes=", "-p=")):
                chosen = word.split("=", 1)[1]
            elif any(re.fullmatch(pattern, word) for pattern in ignored):
                continue
            elif SHARED.match(word):
                options.append(word)
            elif MODULE.match(word) and (not triples or not word.startswith("-mtriple=") or any(re.fullmatch(triple, word[9:]) for triple in triples)):
                options.append(word)
            # Remarks go to a file of their own, which is not compared.
            elif word not in HARMLESS and not word.startswith("-pass-remarks-output="):
                break
        else:
            if chosen and set(re.findall(r"[\w-]+", chosen)) & set(names) and (chosen, tuple(options)) not in found:
                found.append((chosen, tuple(options)))
    return found


def merge_groups(module):
    """Gives attribute groups with the same content one number. They can only differ in what was taken out before."""
    definitions = re.findall(r"^attributes #(\d+) = (.*)$", module, re.M)
    first, numbers = {}, {}
    for number, content in definitions:
        numbers[number] = first.setdefault(content, str(len(first)))
    lines = []
    for line in module.split("\n"):
        definition = re.match(r"attributes #(\d+) = (.*)$", line)
        if not definition:
            # Not in names, strings or comments: a reference stands after a space.
            lines.append(re.sub(r"(?<= )#(\d+)(?=[ ,\n]|$)", lambda match: "#" + numbers.get(match[1], match[1]), line))
        else:
            merged = "attributes #%s = %s" % (numbers[definition[1]], definition[2])
            if merged not in lines[-len(definitions) - 1:]:
                lines.append(merged)
    return "\n".join(lines)


def with_layout(data, module):
    """opt gives modules without a data layout the default one of their target triple."""
    layout = re.search(r"^target datalayout = .*$", module, re.M)
    if not layout or re.search(rb"^target datalayout", data, re.M):
        return data
    return re.sub(rb"^(?=target triple)", layout[0].encode() + b"; ", data, count=1, flags=re.M).replace(b"; target triple", b"\ntarget triple", 1)


def compare(path, settings, show):
    data = pathlib.Path(path).read_bytes()
    chosen = [(words[0], tuple(words[1:])) for words in map(str.split, settings["pipeline"])] or pipelines(data, " ".join(settings["passes"]).split(), settings["triple"], settings.get("ignore", ()))
    use_stderr = "stderr" in settings["output"]
    reprint = bool(settings["reprint"])
    worst = "same" if chosen else "skipped"
    report = []
    for pipeline, options in chosen:
        changes = tuple(option for option in options if MODULE.match(option))
        given = data
        try:
            if reprint:
                code, module, _ = oracle(data, "no-op-module", changes)
                if code != 0:
                    continue
                given = b"\n".join(line for line in module.encode("latin1").split(b"\n") if not line.lstrip().startswith(b"uselistorder"))
            code, module, messages = oracle(given, pipeline, options, use_stderr)
        except RuntimeError as error:
            raise RuntimeError("%s: %s" % (path, error)) from None
        if code != 0:
            continue
        source = given if reprint else oracle(data, "no-op-module", changes)[1].encode("latin1") if changes else with_layout(data, module)
        ours = (ir.run if use_stderr else ir.run_with_tail)([ir.BLLC, "-emit-llvm", "-passes=" + pipeline, *(option for option in options if option not in changes)], source, timeout=1800)
        if ours[0] == 1:
            result = "unsupported" if "not supported yet" in ours[2] else "reject"
            report.append(ours[2])
        elif ours[0] != 0:
            # Also if there was no answer in time: the first line of the report says "timeout" then.
            result = "crash"
            report.append("%s\n%s" % (ours[0], ours[2][-1500:]))
        else:
            want, got = (messages, ours[2]) if use_stderr else (ir.normalize(module), ir.normalize(ours[1]))
            if changes:
                # opt puts these on the declarations of its own intrinsics as well.
                want, got = (merge_groups(re.sub(r' "target-(cpu|features)"="[^"]*"', "", text)) for text in (want, got))
            result = "same" if want == got else "diff"
            if result == "diff":
                if not use_stderr:
                    check = ir.run([ir.ORACLE / "opt", "-passes=verify", "-disable-output"], ours[1].encode("latin1"))
                    if check[0] != 0:
                        result = "invalid"
                        report.append(check[2][:1500])
                # This can take gigabytes.
                if show:
                    report.extend(difflib.unified_diff(want.split("\n"), got.split("\n"), "upstream", "bllc", lineterm=""))
        if result != "same":
            report.append("--- %s with %s" % (result, " ".join((pipeline,) + options)))
        worst = max(worst, result, key=SEVERITY.index)
    if show and report:
        print("\n".join(["=== " + path] + report), flush=True)
    return worst


def main():
    expectation = pathlib.Path(sys.argv[-1])
    show = "--show" in sys.argv
    settings = {"glob": [], "every": ["1"], "passes": [], "pipeline": [], "triple": [], "ignore": [], "output": [], "varies": [], "skip": [], "reprint": []}
    header, expected = [], set()
    for line in expectation.read_text().splitlines():
        key, _, value = line.partition(" ")
        if key in settings:
            header.append(line)
            settings[key].append(value)
        elif line:
            expected.add(line)
    files = sorted({file for pattern in settings["glob"] for file in glob.glob(ir.TESTS + pattern, recursive=True)})
    files = files[::int(settings["every"][-1])]
    files = [file for file in files if file[len(ir.TESTS):] not in settings["skip"]]
    assert files
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("JOBS", os.cpu_count()))) as executor:
        results = list(executor.map(lambda file: compare(file, settings, show), files))
    actual = {"%s %s" % (result, file[len(ir.TESTS):]) for result, file in zip(results, files) if result not in ("same", "skipped")}
    actual -= {"diff " + path for path in settings["varies"]}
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
