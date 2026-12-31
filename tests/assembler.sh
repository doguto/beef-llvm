# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# bllc assembles like llvm-mc: hand-written files, random instructions in both syntaxes, and the output of llc for some of upstream's tests.
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
"$BLFUZZ" x86inst 3 "${SEED:-1}" "$T/cases"
scripts/compare-assembler.py lines "$T/cases" &
lines=$!
scripts/compare-assembler.py files tests/assembler/*.s
scripts/compare-assembler.py exact tests/assembler/{instructions,intel,intel-errors}.s
scripts/compare-assembler.py text "$T/cases"
scripts/compare-assembler.py llc 24 "${BEEF_LLVM_TOOLCHAIN:-.toolchain}/llvm-project/llvm/test/CodeGen/X86"
wait $lines
