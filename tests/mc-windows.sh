# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# bllc assembles upstream's tests of llvm-mc for Windows to the same assembly and the same objects, apart from the RUN lines listed.
scripts/compare-mc.py tests/assembler/windows.txt
