# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# bltblgen generates the same tables for the library as upstream's llvm-tblgen: intrinsics, attributes, value types, runtime
# calls, directives, command line options and target definitions.
scripts/compare-tablegen.py tests/tablegen/library-backends.txt
scripts/compare-tablegen.py tests/tablegen/library-backends-tests.txt
# The documentation of instructions, and the index for editors.
scripts/compare-tablegen.py tests/tablegen/documentation.txt
