# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# loop-unroll changes upstream's tests in the same way as upstream, apart from the files listed: with the options of the tests, and
# with its defaults.
for list in tests/passes/loop-unroll.txt tests/passes/loop-unroll-more.txt; do
	scripts/compare-passes.py "$list"
done
