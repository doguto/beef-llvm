# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
[ "$("$BLLC" --version)" = "bllc (LLVM 22.1.8 port)" ]
if "$BLLC" 2>/dev/null; then echo "bllc without arguments must fail"; exit 1; fi
