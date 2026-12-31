# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# bllc selects the same machine instructions as upstream, for upstream's tests and random functions.
scripts/compare-selection.py tests/codegen/x86-selection.txt
scripts/compare-selection.py random 1 100
# All machine passes that follow leave the same functions as upstream, too.
scripts/compare-selection.py tests/codegen/x86-machine.txt
