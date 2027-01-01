# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Code for exceptions that return through setjmp buffers is the same as that of llc, for upstream's tests and for a C++ program.
llvm=$BEEF_LLVM_TOOLCHAIN/llvm-project/llvm/test/CodeGen
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
failed=0
for input in "$llvm"/X86/{sjlj-baseptr,sjlj-eh-musttail,sjlj-eh,sjlj-unwind-inline-asm-codegen,indirect-branch-tracking-eh,indirect-branch-tracking-eh2}.ll \
  tests/codegen/exceptions-O0.ll tests/codegen/exceptions-O2.ll; do
  for options in "" -O0 -relocation-model=pic -filetype=obj; do
    for triple in x86_64-linux-gnu i686-linux-gnu x86_64-linux-gnux32; do
      # Upstream writes "pushq %ebx" here, which no assembler takes.
      [[ $triple$input == *gnux32*sjlj-baseptr.ll ]] && continue
      "$ORACLE/llc" -exception-model=sjlj -mtriple=$triple $options "$input" -o "$work/expected"
      "$BLLC" -exception-model=sjlj -mtriple=$triple $options "$input" -o "$work/actual" </dev/null
      cmp "$work/expected" "$work/actual" || { echo "different: $triple $options $input"; failed=1; }
    done
  done
done
exit $failed
