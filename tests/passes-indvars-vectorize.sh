# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# indvars changes the inputs of the vectorizer tests in the same way as upstream, apart from the files listed.
scripts/compare-passes.py tests/passes/indvars-vectorize.txt
