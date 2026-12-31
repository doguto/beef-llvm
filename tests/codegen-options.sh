#!/usr/bin/env bash
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# The options of llc give the same output in bllc, for the calls in upstream's tests.
set -euo pipefail
cd "$(dirname "$0")/.."

scripts/compare-options.py tests/codegen/x86-options.txt
