# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# The discriminators that add-discriminators gives to instructions of one line are those of upstream, apart from the files listed.
for list in tests/passes/add-discriminators*.txt; do
	scripts/compare-passes.py "$list"
done
