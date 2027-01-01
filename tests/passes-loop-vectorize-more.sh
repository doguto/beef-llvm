# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# loop-vectorize with forced factors, and on the tests of other passes
for list in tests/passes/loop-vectorize-{forced,more}.txt; do
	scripts/compare-passes.py "$list"
done
