#!/usr/bin/env bash
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# GlobalISel does the same as upstream's for upstream's tests of it, pass by pass and for whole functions, and the
# programs that it compiles do what they do when upstream's llc compiles them with SelectionDAG.
set -euo pipefail
cd "$(dirname "$0")/.."

scripts/compare-options.py tests/codegen/x86-globalisel.txt
for level in -O0 -O2; do
	scripts/compare-codegen.py --bllc=-global-isel --bllc=-global-isel-abort=0 --bllc=$level programs tests/codegen/*.ll
	scripts/compare-codegen.py --bllc=-global-isel --bllc=-global-isel-abort=0 --bllc=$level random 1 50
done
