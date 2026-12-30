#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Adds the license notice to the source files that lack it. With --check, lists them and fails instead."""
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts/gen"))
import license

COMMENTS = {".bf": "//", ".c": "//", ".cpp": "//", ".py": "#", ".sh": "#", ".s": "#", ".ll": ";", ".td": "//"}

files = subprocess.run(["git", "ls-files", "-co", "--exclude-standard"], cwd=ROOT, check=True, capture_output=True, text=True).stdout.split("\n")
missing = []
for name in files:
    path = ROOT / name
    comment = COMMENTS.get(path.suffix)
    if comment is None or not path.is_file():
        continue
    text = path.read_text()
    notice = "\n".join(license.lines(comment)) + "\n"
    start = text.index("\n") + 1 if text.startswith("#!") else 0
    if text.startswith(notice, start):
        continue
    missing.append(name)
    if "--check" not in sys.argv:
        path.write_text(text[:start] + notice + text[start:])
print("\n".join(missing))
sys.exit("--check" in sys.argv and len(missing) > 0)
