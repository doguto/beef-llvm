# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# loop-idiom and the analysis for loops that compute a CRC do the same as upstream, apart from the files listed.
for list in tests/passes/loop-idiom.txt tests/passes/loop-idiom-more.txt tests/passes/hash-recognize.txt; do
	scripts/compare-passes.py "$list"
done
