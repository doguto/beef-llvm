# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Random operands for every x86-64 instruction: upstream reads the encoding back as the same text, and assembles the text to the same encoding.
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
seed=${SEED:-1}
jobs=()
for i in 1 2 3 4; do
	(
		"$BLFUZZ" x86inst 15 $((seed * 4 + i)) "$T/$i.cases"
		python3 scripts/compare-encoding.py "$ORACLE" "$T/$i.cases" tests/x86-encode.exceptions "$T/$i.unused" >"$T/$i.log" ||
			{ head -60 "$T/$i.log"; exit 1; }
	) &
	jobs+=($!)
done
failed=0
for job in "${jobs[@]}"; do wait "$job" || failed=1; done
[ $failed = 0 ]
# An exception that no case needed is out of date.
sort "$T"/*.unused | uniq -c | awk '$1 == 4 { print "exception without a case: " $2, $3; stale = 1 } END { exit stale }'
