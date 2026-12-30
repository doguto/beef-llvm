# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# loop-unroll with a trip count that is only known at run time does the same as upstream, apart from the files listed. The rest of
# the iterations is run behind the unrolled loop, and in front of it.
for list in tests/passes/loop-unroll-runtime.txt tests/passes/loop-unroll-prolog.txt; do
	scripts/compare-passes.py "$list"
done
