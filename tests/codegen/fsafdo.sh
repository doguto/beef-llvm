# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Profiles for flow-sensitive discriminators change machine code in the same way as upstream.
inputs=${BEEF_LLVM_TOOLCHAIN:-.toolchain}/llvm-project/llvm/test/CodeGen/X86
folder=$(mktemp -d)
trap 'rm -rf "$folder"' EXIT
"$ORACLE/llvm-profdata" merge --sample -profile-isfs --extbinary -o "$folder/probe" "$inputs/Inputs/fsloader-probe.afdo"
"$ORACLE/llvm-profdata" merge --sample -profile-isfs -o "$folder/0" "$inputs/Inputs/fsloader.afdo"
"$ORACLE/llvm-profdata" merge --sample -profile-isfs -o "$folder/1" "$inputs/Inputs/fsloader_v1.afdo"
loads="-disable-ra-fsprofile-loader=false -disable-layout-fsprofile-loader=false"

compare() {
	local input=$inputs/fsafdo_$1.ll
	shift
	"$ORACLE/llc" -enable-fs-discriminator "$@" -o "$folder/expected" < "$input"
	"$BLLC" -mtriple=x86_64-unknown-linux-gnu -enable-fs-discriminator "$@" -o "$folder/actual" < "$input"
	diff -u "$folder/expected" "$folder/actual"
}
compare probe2 -fs-profile-file="$folder/probe" $loads
compare test2 -improved-fs-discriminator=false -fs-profile-file="$folder/0" $loads
compare test2 -improved-fs-discriminator=true -fs-profile-file="$folder/1" $loads
compare test2 -improved-fs-discriminator=true -fs-profile-file="$folder/1"
compare test2 -improved-fs-discriminator=true -fs-profile-file="$inputs/Inputs/fsloader_v1.afdo" -profile-isfs $loads
compare test2 -improved-fs-discriminator=true -fs-profile-file="$inputs/Inputs/fsloader_v1.afdo" $loads
compare test3 -improved-fs-discriminator=false -fs-profile-file="$folder/0" $loads
compare test3 -improved-fs-discriminator=true -fs-profile-file="$folder/1" $loads
# The numbers that -show-fs-branchprob prints. Upstream has them in builds with assertions only, so they come from its tests.
check_numbers() {
	local input=$inputs/fsafdo_$1.ll
	grep -E "^; LOADER($2)?:" "$input" | grep -o "Set branch.*" | sort > "$folder/expected"
	shift 2
	"$BLLC" -mtriple=x86_64-unknown-linux-gnu -enable-fs-discriminator -show-fs-branchprob $loads "$@" -o "$folder/actual" < "$input" 2>&1 |
		grep "Set branch" | sort > "$folder/numbers"
	[ -s "$folder/expected" ] && [ -z "$(comm -23 "$folder/expected" "$folder/numbers")" ]
}
check_numbers probe2 "" -fs-profile-file="$folder/probe"
check_numbers test2 V0 -improved-fs-discriminator=false -fs-profile-file="$folder/0"
check_numbers test2 V1 -improved-fs-discriminator=true -fs-profile-file="$folder/1"
