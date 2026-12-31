# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# The cost model agrees with upstream's for the target-independent defaults and for x86 CPUs with different vector units,
# and in upstream's own tests for x86.
scripts/compare-costs.py none x86_64-unknown-linux-gnu x86_64-unknown-linux-gnu:core2 x86_64-unknown-linux-gnu:btver2 \
	x86_64-unknown-linux-gnu:x86-64-v3 x86_64-unknown-linux-gnu:skylake-avx512 \
	x86_64-unknown-linux-gnu:znver4 i686-unknown-linux-gnu i686-pc-windows-msvc:pentium4
scripts/compare-passes.py tests/passes/cost-model.txt
