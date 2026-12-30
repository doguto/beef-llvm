# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Every test of the X86 code generator and of instcombine with an X86 target triple, which enables the folds of X86 intrinsics.
scripts/compare-passes.py tests/passes/instcombine-x86.txt
