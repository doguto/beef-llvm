# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# blcov prints the same as llvm-cov, apart from what is listed.
scripts/compare-profdata.py tests/cov/report.txt

# The mappings in upstream's tests without a profile, in every format
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
ours=${BIN:-build/Release_Linux64/blcov}/blcov
git -C "$ORACLE/../../llvm-project" archive HEAD llvm/test/tools/llvm-cov/Inputs | tar x -C "$temp"
count=0
for input in "$temp"/llvm/test/tools/llvm-cov/Inputs/*.{covmapping,o,o32l}; do
	for options in "export" "export -summary-only" "export -skip-expansions -skip-functions" "export -format=lcov" \
		"export -format=lcov -unify-instantiations=0" "report -show-mcdc-summary -show-instantiation-summary"; do
		status=0
		"$ORACLE/llvm-cov" $options "$input" -empty-profile > "$temp/expected" 2>&1 || status=$?
		# Without a profile, upstream crashes for bitmaps of an old version.
		test $status -lt 128 || continue
		ourStatus=0
		"$ours" $options "$input" -empty-profile > "$temp/actual" 2>&1 || ourStatus=$?
		cmp "$temp/expected" "$temp/actual" || { echo "$options $input"; exit 1; }
		test $status = $ourStatus
		count=$((count + 1))
	done
done
echo "$count outputs same"
