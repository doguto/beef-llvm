# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# insert-gcov-profiling changes modules and writes .gcno files as upstream does.
project=$(cd "${BEEF_LLVM_TOOLCHAIN:-.toolchain}" && pwd)/llvm-project
folder=$(mktemp -d)
trap 'rm -rf "$folder"' EXIT
work=$folder/work
mkdir "$folder/expected" "$folder/actual"

# One of the two programs, in the same folder because its path gets into the output. Upstream prints both modules.
run() {
	local result=$folder/$1
	shift
	rm -rf "$work"
	mkdir "$work"
	(cd "$work" && "$@" -passes=insert-gcov-profiling "$folder/module.ll" -o "$folder/output.ll")
	"$ORACLE/opt" -S "$folder/output.ll" | grep -v '^; ModuleID' > "$result.ll"
	rm -rf "$result"
	mv "$work" "$result"
}

count=0
# The module for a triple, and options
compare() {
	# Of several units, all but the first get a checksum that upstream has not initialized.
	grep -q '^!llvm.dbg.cu = .*,' "$folder/input.ll" && return
	"$ORACLE/opt" -S "$folder/input.ll" ${1:+-mtriple=$1} -o "$folder/module.ll"
	shift
	run expected "$ORACLE/opt" -S "$@"
	run actual "$BLLC" -emit-llvm "$@"
	diff -u "$folder/expected.ll" "$folder/actual.ll"
	diff -r "$folder/expected" "$folder/actual"
	count=$((count + 1))
}

for path in $(git -C "$project" ls-tree --name-only HEAD llvm/test/Transforms/GCOVProfiling/); do
	git -C "$project" show "HEAD:$path" > "$folder/test"
	# Some tests add a line that says where the files go.
	{
		sed "s|PATTERN|$work|g" "$folder/test"
		sed -n "s|^; RUN: echo '\(![0-9].*\)' > .*|\1|p" "$folder/test" | sed "s|%/t|$work|g"
	} > "$folder/input.ll"
	for triple in x86_64-unknown-linux-gnu s390x-unknown-linux mips-linux-gnu; do
		compare $triple
	done
	compare '' -gcov-atomic-counter -default-gcov-version='B21*'
done

# Other functions with debug information
for input in "$project"/llvm/test/Transforms/{AddDiscriminators,SampleProfile,PGOProfile,Inline,SimplifyCFG,LoopVectorize,InstCombine}/*.ll; do
	grep -q '^!llvm.dbg.cu' "$input" || continue
	(mkdir -p "$work" && cd "$work" && "$ORACLE/opt" -passes=insert-gcov-profiling -disable-output "$input" -gcov-atomic-counter) 2> /dev/null > /dev/null || continue
	cp "$input" "$folder/input.ll"
	compare ''
done
echo "gcov: $count modules are the same"
