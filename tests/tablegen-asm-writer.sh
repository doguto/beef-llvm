# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# bltblgen generates the same assembly writers as upstream's llvm-tblgen for all targets, their variants and upstream's tests.
scripts/compare-tablegen.py tests/tablegen/asm-writer.txt
scripts/compare-tablegen.py tests/tablegen/asm-writer-variants.txt
