# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# What the lists of tests/bitcode-*.sh do not show: options, the wrapper header, and errors.
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fails() {
	if "$BLLC" "${@:2}" >"$T/out" 2>"$T/error"; then echo "expected an error: $1"; exit 1; fi
	grep -q "^bllc: .*$1" "$T/error" || { echo "expected \"$1\", got:"; cat "$T/error"; exit 1; }
}
cat >"$T/in.ll" <<'END'
source_filename = "in"

@table = internal constant [2 x ptr] [ptr @twice, ptr @twice]

define i32 @twice(i32 %x) {
entry:
  %y = add nsw i32 %x, %x
  ret i32 %y
}
END

# bllc reads what it wrote, from a file and from standard input.
"$BLLC" -emit-llvm "$T/in.ll" | sed 1d >"$T/expected"
"$BLLC" -emit-bc "$T/in.ll" -o "$T/in.bc"
"$BLLC" -emit-llvm "$T/in.bc" | sed 1d | diff "$T/expected" -
"$BLLC" -emit-llvm <"$T/in.bc" | sed 1d | diff "$T/expected" -

# Passes run on bitcode as well.
"$BLLC" -emit-bc -passes=verify "$T/in.bc" | "$ORACLE/llvm-dis" | sed 1d | diff "$T/expected" -

# Targets for Darwin get a wrapper header.
(echo 'target triple = "x86_64-apple-macosx10.9.0"'; cat "$T/in.ll") >"$T/darwin.ll"
"$BLLC" -emit-bc "$T/darwin.ll" -o "$T/darwin.bc"
[ "$(head -c4 "$T/darwin.bc" | od -An -tx1 | tr -d ' ')" = dec0170b ]
"$BLLC" -emit-llvm "$T/darwin.bc" | sed 1d | diff <("$ORACLE/llvm-dis" <"$T/darwin.bc" | sed 1d) -

# Unsupported and broken files.
(cat "$T/in.ll"; echo '^0 = module: (path: "in", hash: (0, 0, 0, 0, 0))'; echo '^1 = gv: (name: "twice", summaries: (function: (module: ^0, flags: (linkage: external, visibility: default, notEligibleToImport: 0, live: 0, dsoLocal: 0, canAutoHide: 0, importType: definition), insts: 2)))') >"$T/summary.ll"
"$ORACLE/llvm-as" "$T/summary.ll" -o "$T/summary.bc"
fails "module summary index is not supported yet" -emit-llvm "$T/summary.bc"
"$ORACLE/llvm-cat" -b "$T/in.bc" "$T/in.bc" -o "$T/two.bc"
fails "more than one module in a file is not supported yet" -emit-llvm "$T/two.bc"
head -c 4 "$T/in.bc" >"$T/short.bc"
fails "Expected a module" -emit-llvm "$T/short.bc"
head -c 400 "$T/in.bc" >"$T/short.bc"
fails "it ends outside of the file" -emit-llvm "$T/short.bc"

# Code generation takes bitcode like text.
"$ORACLE/llvm-as" tests/codegen/ints-O2.ll -o "$T/ints.bc"
diff <("$BLLC" -filetype=asm tests/codegen/ints-O2.ll) <("$BLLC" -filetype=asm "$T/ints.bc")
