# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Random straight-line code is vectorized in the same way as by upstream, and does the same afterwards.
set -e
scripts/fuzz-slp.py --run 10 1 100
scripts/fuzz-slp.py --run 10 --options=-slp-threshold=-100 101 200
