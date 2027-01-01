# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# The debug information for upstream's tests is the one that llc writes, apart from the files listed.
for list in tests/codegen/debug-info*.txt; do
	scripts/compare-assembly.py "$list"
done
# The assembler makes the same debug information of upstream's assembly.
scripts/compare-assembler.py llc 4 "${BEEF_LLVM_TOOLCHAIN:-.toolchain}"/llvm-project/llvm/test/DebugInfo/{X86,Generic}
