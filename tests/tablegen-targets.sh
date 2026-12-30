# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# bltblgen against llvm-tblgen on the descriptions of all targets, then options and errors.
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
scripts/compare-tablegen.py tests/tablegen/targets.txt

printf 'class Color;\ndef Red : Color;\ndef Blue10 : Color;\ndef Blue9 : Color;\n#ifdef MORE\ndef Zinc : Color;\n#endif\n' >"$T/colors.td"
[ "$("$BLTBLGEN" -print-enums -class=Color "$T/colors.td")" = "Blue9, Blue10, Red, " ]
[ "$("$BLTBLGEN" -print-enums -class Color -DMORE - <"$T/colors.td")" = "Blue9, Blue10, Red, Zinc, " ]
"$BLTBLGEN" -null-backend "$T/colors.td" | cmp - /dev/null
"$BLTBLGEN" "$T/colors.td" -o "$T/out"
"$ORACLE/llvm-tblgen" "$T/colors.td" | cmp - "$T/out"

fails() {
	if "$BLTBLGEN" "${@:2}" >"$T/out" 2>"$T/error"; then echo "expected an error: $1"; exit 1; fi
	grep -q "$1" "$T/error" || { echo "expected \"$1\", got:"; cat "$T/error"; exit 1; }
}
fails "unsupported option '-gen-global-isel'" -gen-global-isel "$T/colors.td"
fails "Could not open input file" "$T/missing.td"
fails "The class 'Shape' is not defined" -print-enums -class Shape "$T/colors.td"
