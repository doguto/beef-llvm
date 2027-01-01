# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# The passes that prepare functions for the exception handling of Windows do what those of upstream do, for upstream's tests apart from those listed.
for list in win-eh-prepare x86-winehstate; do
	scripts/compare-passes.py "tests/passes/$list.txt"
done
