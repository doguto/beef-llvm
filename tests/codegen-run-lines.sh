#!/usr/bin/env bash
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# The RUN lines of tests from upstream give FileCheck the same input with bllc in place of llc. These are tests that need files made by earlier lines.
set -euo pipefail
cd "$(dirname "$0")/.."

scripts/compare-run.py tests/codegen/run-lines.txt
scripts/compare-run.py tests/codegen/run-lines-wineh.txt
