# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# The assembly for Windows is that of upstream, for upstream's tests apart from the files listed.
for list in windows windows-x86-64 windows-x86-32 windows-mingw; do
	scripts/compare-assembly.py "tests/codegen/$list.txt"
done
