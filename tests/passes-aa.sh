# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# The alias analyses answer all pairs of accesses in upstream's tests as upstream does, apart from the files listed.
for list in tests/passes/aa*.txt; do
	scripts/compare-passes.py "$list"
done
