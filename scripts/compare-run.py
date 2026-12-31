#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Runs the RUN lines of tests from upstream with llc and with bllc, and compares what each FileCheck would read.

Usage: compare-run.py [--diff] LIST
A line of the list has the path of a test below llvm/test, and optionally the word "ok", "diff" or "unsupported" for what is known about it ("ok" if none).
Ends with 1 if a test does not do what the list says. BLLC and ORACLE have the programs.
"""
import concurrent.futures
import difflib
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.join(os.environ['BEEF_LLVM_TOOLCHAIN'], 'llvm-project/llvm/test')
ORACLE = os.environ['ORACLE']
BLLC = os.path.abspath(os.environ['BLLC'])
RECORD = '''#!/bin/bash
# Keeps what FileCheck gets, by the number of the call.
input=/dev/stdin
while [ $# != 0 ]; do
  case "$1" in
    --input-file=*|-input-file=*) input="${1#*=}" ;;
    --input-file|-input-file) input="$2"; shift ;;
  esac
  shift
done
cat "$input" > "$(mktemp "$RECORD/$STEP.XXXXXX")"
'''


def run_lines(path):
    lines, pending = [], ''
    for line in open(path, errors='replace'):
        match = re.search(r'RUN:(.*)', line)
        if not match:
            continue
        text = pending + match.group(1).strip()
        if text.endswith('\\'):
            pending = text[:-1] + ' '
        else:
            lines.append(text)
            pending = ''
    return lines


def record(test, program, folder):
    """The inputs of the FileChecks for each line, with the errors of the program."""
    tools = os.path.join(folder, 'tools')
    os.makedirs(tools)
    for name in os.listdir(ORACLE):
        os.symlink(os.path.join(ORACLE, name), os.path.join(tools, name))
    if program:
        os.remove(os.path.join(tools, 'llc'))
        os.symlink(program, os.path.join(tools, 'llc'))
    if os.path.lexists(os.path.join(tools, 'FileCheck')):
        os.remove(os.path.join(tools, 'FileCheck'))
    with open(os.path.join(tools, 'FileCheck'), 'w') as file:
        file.write(RECORD)
    os.chmod(os.path.join(tools, 'FileCheck'), 0o755)
    with open(os.path.join(tools, 'not'), 'w') as file:
        file.write('#!/bin/bash\n[ "$1" = --crash ] && shift\n! "$@"\n')
    os.chmod(os.path.join(tools, 'not'), 0o755)
    records = os.path.join(folder, 'records')
    # Both programs see the same names of files.
    work = os.path.join(folder, 'work')
    os.makedirs(records)
    os.makedirs(work)
    path = os.path.join(ROOT, test)
    results = []
    for step, line in enumerate(run_lines(path)):
        line = re.sub(r'%\{[^}]*\}', '', line)
        for name, value in (('%s', path), ('%S', os.path.dirname(path)), ('%p', os.path.dirname(path)), ('%t', 'out')):
            line = re.sub(re.escape(name) + r'(?![a-z{])', lambda _: value, line)
        environment = dict(os.environ, PATH=tools + ':' + os.environ['PATH'], RECORD=records, STEP=str(step))
        try:
            done = subprocess.run(['bash', '-c', 'set -o pipefail; ' + line], cwd=work, env=environment, capture_output=True, stdin=subprocess.DEVNULL, timeout=120)
            errors, code = done.stderr.decode(errors='replace'), done.returncode
        except subprocess.TimeoutExpired:
            errors, code = 'timeout', -1
        inputs = []
        for name in sorted(os.listdir(records)):
            if name.startswith(f'{step}.'):
                inputs.append(open(os.path.join(records, name), errors='replace').read())
        results.append((line, code, sorted(inputs), errors))
    return results


def clean(text):
    # The lines that name the program, and columns of white space.
    text = re.sub(r'.*\.ident.*\n', '', text)
    # What upstream says about its own crash.
    text = re.sub(r'(?s)PLEASE submit a bug report.*', '', text)
    return [re.sub(r'\s+', ' ', line).strip() for line in text.splitlines() if line.strip()]


def compare(test):
    folder = tempfile.mkdtemp()
    try:
        expected = record(test, None, os.path.join(folder, 'a'))
        actual = record(test, BLLC, os.path.join(folder, 'b'))
    finally:
        shutil.rmtree(folder)
    details, result = [], 'ok'
    for (line, code, inputs, _), (_, other_code, other_inputs, errors) in zip(expected, actual):
        before = [row for text in inputs for row in clean(text)]
        after = [row for text in other_inputs for row in clean(text)]
        if code == other_code and before == after:
            continue
        if re.search(r'not supported|unsupported|unknown option|unknown argument', errors + '\n'.join(after)):
            result = 'unsupported' if result == 'ok' else result
        else:
            result = 'diff'
        details.append(f'  {line}\n  exit {code} and {other_code}  {errors[:300].strip()}')
        details += ['    ' + row for row in list(difflib.unified_diff(before, after, lineterm='', n=2))[2:60]]
    return result, details


def main():
    arguments = sys.argv[1:]
    shows = '--diff' in arguments
    entries = []
    for line in open([item for item in arguments if item != '--diff'][0]):
        words = line.split('#')[0].split()
        if words:
            entries.append((words[0], words[1] if len(words) > 1 else 'ok'))
    failures = 0
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
        for (test, known), (result, details) in zip(entries, pool.map(lambda entry: compare(entry[0]), entries)):
            if result != known:
                failures += 1
                print(f'{test}: {result}, but the list says {known}')
            if shows and details:
                print(f'{test} {result}')
                print('\n'.join(details))
    print(f'{len(entries) - failures} of {len(entries)} tests are as the list says')
    sys.exit(failures != 0)


main()
