# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Old intrinsics and other old forms become the same IR as upstream makes of them. Upstream's own tests are in the lists of ir-text.sh and
# bitcode-*.sh; tests/auto-upgrade/ has those of targets whose tests are not in the toolchain, and what only bitcode can have.
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for input in tests/auto-upgrade/*.ll; do
	"$ORACLE/opt" -S <"$input" >"$work/expected.ll"
	"$BLLC" -emit-llvm -o "$work/actual.ll" - <"$input"
	diff "$work/expected.ll" "$work/actual.ll"
	# llvm-as does not upgrade what upstream's parser leaves alone; readers of the bitcode have to.
	"$ORACLE/llvm-as" <"$input" >"$work/input.bc"
	"$ORACLE/llvm-dis" <"$work/input.bc" >"$work/expected.ll"
	"$BLLC" -emit-llvm -o "$work/actual.ll" - <"$work/input.bc"
	diff "$work/expected.ll" "$work/actual.ll"
done
# After the upgrade, the code generator selects the same instructions, too.
scripts/compare-selection.py tests/codegen/x86-upgrade.txt
