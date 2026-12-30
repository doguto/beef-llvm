# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Objects from the object streamer are, byte for byte, what upstream assembles from the text of the assembly streamer. One of them runs.
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT

compare() # name kind seed
{
	"$BLFUZZ" object "$2" "$3" "$T/$1.s" "$T/$1.o"
	"$ORACLE/llvm-mc" -triple=x86_64-linux-gnu -mattr=+egpr -filetype=obj "$T/$1.s" -o "$T/$1.expected.o"
	if ! cmp "$T/$1.o" "$T/$1.expected.o"; then
		for file in "$T/$1.o" "$T/$1.expected.o"; do
			{ "$ORACLE/llvm-readobj" --all "$file"; "$ORACLE/llvm-objdump" -drs "$file"; } | sed '/^File: /d; /file format/d' >"$file.txt"
		done
		diff "$T/$1.o.txt" "$T/$1.expected.o.txt" | head -40
		return 1
	fi
}

compare program program 0
compare various various 0
jobs=()
for part in 0 1 2 3; do
	(for ((seed = part; seed < 400; seed += 4)); do compare "random$seed" random "$seed"; done) &
	jobs+=($!)
done
failed=0
for job in "${jobs[@]}"; do wait "$job" || failed=1; done
[ $failed = 0 ]

printf 'hello from "beef"\t\\o/\nbye\n' >"$T/expected"
for mode in -pie -no-pie; do
	cc $mode "$T/program.o" -o "$T/program"
	"$T/program" | diff "$T/expected" -
done

# What an object cannot represent is an error that names it.
for ((mistake = 1; mistake <= $(wc -l <tests/elf-object.errors); mistake++)); do
	if "$BLFUZZ" object mistake "$mistake" "$T/mistake.s" "$T/mistake.o" 2>>"$T/errors" || [ -e "$T/mistake.o" ]; then
		echo "mistake $mistake was accepted"
		exit 1
	fi
done
diff tests/elf-object.errors "$T/errors"
