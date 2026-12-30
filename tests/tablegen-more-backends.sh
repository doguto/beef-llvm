# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# bltblgen generates the same tables with the smaller backends as upstream's llvm-tblgen for all targets and upstream's tests,
# with the same messages.
scripts/compare-tablegen.py tests/tablegen/more-backends.txt
scripts/compare-tablegen.py tests/tablegen/more-backends-tests.txt

# No target and no test of upstream's llvm/test uses -gen-automata.
INCLUDE=${BEEF_LLVM_TOOLCHAIN:-.toolchain}/llvm-project/llvm/include
diff <("$ORACLE/llvm-tblgen" -gen-automata -I "$INCLUDE" tests/tablegen/inputs/automata.td) \
  <("$BLTBLGEN" -gen-automata -I "$INCLUDE" tests/tablegen/inputs/automata.td)
