# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Random loops over arrays are vectorized in the same way as upstream does it, and the programs print the same.
scripts/fuzz-vectorizer.py 1 60
scripts/fuzz-vectorizer.py --run 1 30
