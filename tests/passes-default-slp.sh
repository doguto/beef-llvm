# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# The default pipelines with the SLP vectorizer, but without that of loops, change upstream's tests in the same way as upstream,
# apart from the files listed.
set -e
scripts/compare-passes.py tests/passes/default-o2-slp.txt
scripts/compare-passes.py tests/passes/default-o3-slp.txt
