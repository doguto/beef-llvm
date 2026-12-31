# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# atomic-expand and scalarize-masked-mem-intrin change upstream's tests in the same way as upstream, for several processors.
scripts/compare-passes.py tests/passes/before-selection.txt
