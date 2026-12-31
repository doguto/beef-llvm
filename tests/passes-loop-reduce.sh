# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# bllc gives the same IR as opt with loop-reduce, loop-term-fold and select-optimize, the passes before instruction selection that
# need a cost model.
for list in tests/passes/loop-reduce*.txt tests/passes/loop-term-fold.txt tests/passes/select-optimize*.txt; do
	scripts/compare-passes.py "$list"
done
