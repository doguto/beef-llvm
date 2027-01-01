# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# The code model comes from the option, or without it from the module.
for options in "" "-code-model=small" "-relocation-model=pic"
do
	cmp <("$ORACLE/llc" $options tests/codegen/modules/code-model-flag.ll -o -) <("$BLLC" $options tests/codegen/modules/code-model-flag.ll -o -)
done
