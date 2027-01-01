# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# The objects are those of upstream byte by byte, for upstream's tests apart from the files listed.
scripts/compare-assembly.py tests/codegen/x86-object.txt
scripts/compare-assembly.py tests/codegen/x86-block-sections.txt
