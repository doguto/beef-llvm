# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# bltblgen against llvm-tblgen on upstream's tests of the language, in all output formats.
scripts/compare-tablegen.py tests/tablegen/sets.txt
scripts/compare-tablegen.py tests/tablegen/formats.txt
scripts/compare-tablegen.py tests/tablegen/language.txt
