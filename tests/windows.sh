# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# The assembly for Windows, the objects and the debug information in them are those of upstream, for upstream's tests apart from the files listed.
for list in windows windows-x86-64 windows-x86-32 windows-mingw windows-object windows-x86-64-object windows-x86-32-object windows-mingw-object \
	codeview codeview-object codeview-x86-64 codeview-x86-32; do
	scripts/compare-assembly.py "tests/codegen/$list.txt"
done
