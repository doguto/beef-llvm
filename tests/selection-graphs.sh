# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# SelectionDAGBuilder makes sound graphs of upstream's tests for x86-64 ELF, apart from the files listed.
scripts/compare-graphs.py tests/codegen/x86-graphs.txt
