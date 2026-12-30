# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# bltblgen generates the same tables of folded, compressed and named X86 instructions as upstream's llvm-tblgen.
scripts/compare-tablegen.py tests/tablegen/x86-tables.txt
