# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# loop-unroll-full and peeling do the same as upstream, apart from the files listed.
for list in tests/passes/loop-unroll-full.txt tests/passes/loop-unroll-peel.txt; do
	scripts/compare-passes.py "$list"
done
