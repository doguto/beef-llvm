# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""The license notice at the top of every source file."""

NOTICE = [
    "Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,",
    "under the Apache License v2.0 with LLVM Exceptions.",
    "See LICENSE for license information.",
    "SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception",
]


def lines(comment="//"):
    return [f"{comment} {line}" for line in NOTICE]
