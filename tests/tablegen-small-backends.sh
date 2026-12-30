# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# bltblgen generates the same calling conventions, encoders and descriptors of nodes as upstream's llvm-tblgen for all
# targets and upstream's tests, with the same messages.
scripts/compare-tablegen.py tests/tablegen/small-backends.txt
scripts/compare-tablegen.py tests/tablegen/small-backends-tests.txt
scripts/compare-tablegen.py tests/tablegen/sd-node-info-options.txt
