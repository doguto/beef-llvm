# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Machine passes do the same as upstream's, on code that upstream made up to the pass and on its own tests for them.
for list in finalize-isel opt-phis phi-elimination two-address live-intervals block-frequencies register-coalescer upstream-passes; do
	scripts/compare-mir.py "tests/mir/$list.txt"
done
