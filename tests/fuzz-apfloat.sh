# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# APFloat arithmetic, conversion and text agrees with upstream constant folding.
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
"$BLFUZZ" apfloat 40000 "${SEED:-1}" "$T/in.ll" "$T/expected"
"$ORACLE/opt" -S -passes=instsimplify "$T/in.ll" | grep '^  ret ' >"$T/actual"
diff "$T/expected" "$T/actual" | head -20
cmp -s "$T/expected" "$T/actual"
