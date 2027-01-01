# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# blprofdata writes and prints the same as llvm-profdata, apart from what is listed.
for list in tests/profdata/*.txt; do
	scripts/compare-profdata.py "$list"
done
