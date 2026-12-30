#!/bin/bash
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Runs BeefBuild on this workspace, e.g. scripts/beef.sh -config=Release
ROOT=$(cd "$(dirname "$0")/.." && pwd); T=${BEEF_LLVM_TOOLCHAIN:-$ROOT/.toolchain}
export LD_LIBRARY_PATH=$T/llvm/lib
exec "$T/beef/IDE/dist/BeefBuild_boot" -proddir="$ROOT" "$@"
