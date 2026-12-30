# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# indvars changes upstream's tests in the same way as upstream, apart from the files listed.
for list in tests/passes/indvars.txt tests/passes/indvars-more.txt; do
	scripts/compare-passes.py "$list"
done
