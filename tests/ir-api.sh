# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# A module built through the API prints exactly as upstream prints it, and passes upstream's verifier.
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
"$BLFUZZ" irsample | tail -n +2 >"$T/in.ll"
"$ORACLE/opt" -S -passes=verify "$T/in.ll" -o - | tail -n +2 >"$T/out.ll"
diff "$T/in.ll" "$T/out.ll"
