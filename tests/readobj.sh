# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# blreadobj prints the same as llvm-readobj and llvm-readelf, apart from what is listed.
for list in tests/readobj/*.txt; do
	scripts/compare-binutils.py "$list"
done
tool=$PWD/build/Release_Linux64/blreadobj/blreadobj
temp=$(mktemp -d)
trap 'rm -r "$temp"' EXIT

# Other formats end in an error that names them.
format() {
	printf "$1" > "$temp/input"
	head -c 100 /dev/zero >> "$temp/input"
	! "$tool" -h "$temp/input" 2> "$temp/errors"
	grep -q "$2 files are not supported" "$temp/errors"
}
format '\x64\x86' COFF
format '\xcf\xfa\xed\xfe\x07\x00\x00\x01\x03\x00\x00\x00\x01\x00\x00\x00' Mach-O
format '\x00asm\x01\x00\x00\x00' WebAssembly
format '\x01\xdf\x00\x00' XCOFF

# The name selects the default style, and there can be several files.
echo '.globl f; f: ret' | "$ORACLE/llvm-mc" -triple=x86_64 -filetype=obj -o "$temp/a.o"
cp "$temp/a.o" "$temp/b.o"
ln -s "$tool" "$temp/blreadelf"
(cd "$temp"; "$ORACLE/llvm-readelf" -h -s a.o b.o > expected; ./blreadelf -h -s a.o b.o | diff expected -)
(cd "$temp"; "$ORACLE/llvm-readobj" -h -s a.o b.o > expected; "$tool" -h -s a.o b.o | diff expected -)
