# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# The other passes between the optimizer and the instruction selection of x86-64, alone and one after the other.
for list in before-selection-{scalar,reductions,intrinsics,late,late-x86} expand-ir-insts codegenprepare codegenprepare-x86 x86-amx x86-amx-scalar; do
  scripts/compare-passes.py "tests/passes/$list.txt"
done
# The unsafe stack pointer lives in a thread-local variable, or in a slot of Android's thread control block.
scripts/compare-passes.py tests/passes/safe-stack.txt
scripts/compare-passes.py tests/passes/safe-stack-android.txt
