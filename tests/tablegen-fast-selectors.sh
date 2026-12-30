# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# bltblgen generates the same selectors for FastISel and GlobalISel as upstream's llvm-tblgen for all targets and upstream's
# tests, and tells the same reasons why patterns are skipped.
scripts/compare-tablegen.py tests/tablegen/fast-isel.txt
scripts/compare-tablegen.py tests/tablegen/global-isel.txt
scripts/compare-tablegen.py tests/tablegen/global-isel-tests.txt
# The combiners, with several of them in one output for RISC-V.
scripts/compare-tablegen.py tests/tablegen/combiner.txt
scripts/compare-tablegen.py tests/tablegen/combiner-tests.txt
