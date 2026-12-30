# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# bltblgen generates the same instruction information as upstream's llvm-tblgen for all targets and upstream's tests
# of the instructions and their patterns, with the same messages.
scripts/compare-tablegen.py tests/tablegen/instr-info.txt
scripts/compare-tablegen.py tests/tablegen/instr-info-tests.txt
