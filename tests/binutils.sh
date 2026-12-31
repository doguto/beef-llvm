# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# blnm, blsize and blobjdump print the same as llvm-nm, llvm-size and llvm-objdump, apart from what is listed.
for list in tests/binutils/*.txt; do
	scripts/compare-binutils.py "$list"
done
root=$PWD
temp=$(mktemp -d)
trap 'rm -r "$temp"' EXIT
cd "$temp"
cat > a.s <<'END'
.globl f, common
f: call g
.comm common, 24, 8
.data
.quad f
END
"$ORACLE/llvm-mc" -triple=x86_64 -filetype=obj a.s -o a.o
cp a.o b.o
"$ORACLE/llvm-ar" rc archive.a a.o b.o

# Several files, and members of archives with their names and dates.
check() {
	local tool=$1
	shift
	"$ORACLE/llvm-$tool" "$@" > expected
	"$root/build/Release_Linux64/bl$tool/bl$tool" "$@" | diff expected -
}
check nm a.o b.o archive.a
check nm -A -P archive.a a.o
check nm --export-symbols a.o archive.a
check size --common -t a.o archive.a
check size -A a.o b.o
check objdump -a -t -r a.o archive.a

# What is not supported says so.
refuse() {
	local tool=$1
	shift
	! "$root/build/Release_Linux64/bl$tool/bl$tool" "$@" a.o 2> errors
	grep -q "not supported" errors
}
refuse objdump -d
refuse objdump -t -C
refuse nm -C
refuse nm -l
