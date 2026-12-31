# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# bllc selects the same machine instructions as upstream when it runs the passes before selection itself. The second list also has
# selects turned into branches, which upstream only does on request. tests/codegen/x86-whole.txt has all files, which takes too long here.
scripts/compare-selection.py tests/codegen/x86-whole-loops.txt
scripts/compare-selection.py tests/codegen/x86-whole-selects.txt
