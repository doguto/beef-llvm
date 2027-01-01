# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# reg2mem puts all values that other blocks use into memory as upstream does, apart from the files listed.
for list in tests/passes/reg2mem*.txt; do
	scripts/compare-passes.py "$list"
done
