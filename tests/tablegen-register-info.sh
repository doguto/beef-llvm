# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# bltblgen generates the same register tables as upstream's llvm-tblgen for all targets and upstream's tests.
scripts/compare-tablegen.py tests/tablegen/register-info.txt
scripts/compare-tablegen.py tests/tablegen/register-info-options.txt

# With -o, each part goes to its own file next to the main one.
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
LLVM=${BEEF_LLVM_TOOLCHAIN:-.toolchain}/llvm-project/llvm
mkdir "$T/ours" "$T/theirs"
"$BLTBLGEN" -gen-register-info -I "$LLVM/include" -I "$LLVM/lib/Target/X86" "$LLVM/lib/Target/X86/X86.td" -o "$T/ours/X86GenRegisterInfo.inc"
"$ORACLE/llvm-tblgen" -gen-register-info -I "$LLVM/include" -I "$LLVM/lib/Target/X86" "$LLVM/lib/Target/X86/X86.td" -o "$T/theirs/X86GenRegisterInfo.inc"
[ "$(ls "$T/ours" | wc -l)" = 5 ]
diff -r "$T/ours" "$T/theirs"
