# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Expressions, ranges, exit counts and dispositions are printed as upstream prints them, for its own tests and those of loop passes.
scripts/compare-passes.py tests/passes/scalar-evolution.txt
scripts/compare-passes.py tests/passes/scalar-evolution-more.txt
