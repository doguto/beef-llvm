#!/bin/bash
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Release build, Beef unit tests, then every tests/*.sh, of which TEST_JOBS run in parallel (default: one per processor).
set -euo pipefail
cd "$(dirname "$0")/.."
export ORACLE=${BEEF_LLVM_TOOLCHAIN:-$PWD/.toolchain}/llvm/bin
scripts/beef.sh -config=Release
scripts/beef.sh -test
export BLLC=$PWD/build/Release_Linux64/bllc/bllc
export BLFUZZ=$PWD/build/Release_Linux64/blfuzz/blfuzz
export BLTBLGEN=$PWD/build/Release_Linux64/bltblgen/bltblgen
find tests -name '*.sh' -print0 | xargs -0 -r -n1 -P"${TEST_JOBS:-$(nproc)}" bash -c 'bash -euo pipefail "$0" || { echo "FAILED: $0"; exit 1; }'
echo "all tests passed"
