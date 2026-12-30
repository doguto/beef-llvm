# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Machine IR reads and prints as in upstream: its tests for the format, those of machine passes, and what its passes write.
scripts/compare-mir.py tests/mir/format.txt
scripts/compare-mir.py tests/mir/x86.txt
scripts/compare-mir.py tests/mir/generated.txt
