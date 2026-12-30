# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# bltblgen generates the same subtarget information as upstream's llvm-tblgen for all targets and upstream's tests.
# CSKY differs in the order of two macro calls for the same field. Upstream's sort does not define it.
scripts/compare-tablegen.py tests/tablegen/subtarget.txt
scripts/compare-tablegen.py tests/tablegen/target-features.txt
