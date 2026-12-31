# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# The assembly is that of upstream, for upstream's tests apart from the files listed.
for list in x86-assembly x86-assembly-O0 x86-gc-stackmaps x86-fast-isel x86-amx; do
	scripts/compare-assembly.py "tests/codegen/$list.txt"
done
