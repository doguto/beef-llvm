# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# loop-simplify, lcssa, break-crit-edges and mergereturn change upstream's tests in the same way as upstream, apart from
# the files listed. The differences in loop-simplify-more.txt come from its last step, which merges exiting blocks with
# foldBranchToCommonDest of SimplifyCFG.
for list in tests/passes/loop-simplify*.txt tests/passes/exits-and-edges.txt; do
	scripts/compare-passes.py "$list"
done
