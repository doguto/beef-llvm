# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# bltblgen generates the same decoders of instructions as upstream's llvm-tblgen for all targets but X86 and for
# upstream's tests, with the same messages.
scripts/compare-tablegen.py tests/tablegen/disassembler.txt
scripts/compare-tablegen.py tests/tablegen/disassembler-options.txt
scripts/compare-tablegen.py tests/tablegen/disassembler-tests.txt
