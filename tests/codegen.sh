# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Programs print the same whether bllc or llc compiles them, and upstream's tests compile, apart from the files listed.
scripts/compare-codegen.py programs tests/codegen/*.ll
scripts/compare-codegen.py random 1 100
scripts/compare-codegen.py compile tests/codegen/x86.txt
# The text in Intel syntax with all comments. Upstream runs passes there that are not ported yet.
scripts/compare-assembly.py tests/codegen/x86-intel.txt
