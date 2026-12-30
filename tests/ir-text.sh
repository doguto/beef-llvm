# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Parsing and printing upstream's tests gives the same text as upstream, apart from the files listed.
for list in tests/ir-text/*.txt; do
	scripts/compare-ir.py "$list"
done
