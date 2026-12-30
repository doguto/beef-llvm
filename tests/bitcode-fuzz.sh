# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Damaged bitcode ends in an error or is read, but never in a crash or an endless loop.
scripts/fuzz-bc.py 4000 "${SEED:-1}"
