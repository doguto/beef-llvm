#!/bin/bash
# Runs BeefBuild on this workspace, e.g. scripts/beef.sh -config=Release
ROOT=$(cd "$(dirname "$0")/.." && pwd); T=${BEEF_LLVM_TOOLCHAIN:-$ROOT/.toolchain}
export LD_LIBRARY_PATH=$T/llvm/lib
exec "$T/beef/IDE/dist/BeefBuild_boot" -proddir="$ROOT" "$@"
