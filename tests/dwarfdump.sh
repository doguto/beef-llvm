# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# bldwarfdump prints the same as llvm-dwarfdump, apart from what is listed.
for list in tests/dwarfdump/*.txt; do
	scripts/compare-binutils.py "$list"
done
root=$PWD
tool=$PWD/build/Release_Linux64/bldwarfdump/bldwarfdump
temp=$(mktemp -d)
trap 'rm -r "$temp"' EXIT
cd "$temp"

unit() {
	cat <<END
define i32 @$1(i32 %a) !dbg !4 {
  #dbg_value(i32 %a, !8, !DIExpression(), !9)
  %b = add i32 %a, 1, !dbg !9
  ret i32 %b, !dbg !9
}
!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!2, !3}
!0 = distinct !DICompileUnit(language: DW_LANG_C99, file: !1, producer: "none", splitDebugFilename: "$1.dwo", emissionKind: FullDebug)
!1 = !DIFile(filename: "$1.c", directory: "$temp")
!2 = !{i32 7, !"Dwarf Version", i32 $2}
!3 = !{i32 2, !"Debug Info Version", i32 3}
!4 = distinct !DISubprogram(name: "$1", file: !1, line: 1, type: !5, scopeLine: 1, unit: !0, spFlags: DISPFlagDefinition)
!5 = !DISubroutineType(types: !6)
!6 = !{!7, !7}
!7 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!8 = !DILocalVariable(name: "a", arg: 1, scope: !4, file: !1, line: 1, type: !7)
!9 = !DILocation(line: 2, column: 3, scope: !4)
END
}
check() {
	local status=0 actual=0
	"$ORACLE/llvm-dwarfdump" "$@" > expected 2> expected-errors || status=$?
	"$tool" "$@" > output 2> errors || actual=$?
	diff expected output
	diff <(sed "s#$ORACLE/llvm-dwarfdump#tool#" expected-errors) <(sed "s#$tool#tool#" errors)
	test $status = $actual
}

# Split units in .dwo files and in a package beside the program, and archives.
for version in 4 5; do
	for name in first second; do
		unit $name $version | "$ORACLE/llc" -mtriple=x86_64-linux -O1 -function-sections -filetype=obj -split-dwarf-file=$name.dwo -split-dwarf-output=$name.dwo -o $name.o
	done
	check -a -v first.o second.o
	check -a --dwo first.o
	check --debug-info -v --dwo second.o
	check --lookup=0x1 --dwo first.o
	check --name=second --dwo second.o
	check -a -v first.dwo second.dwo
	"$ORACLE/llvm-dwp" first.dwo second.dwo -o first.o.dwp
	check -a -v first.o.dwp
	check --debug-cu-index --debug-tu-index first.o.dwp
	check --verify first.o second.o
	check --verify --error-display=summary --verify-json=report first.dwo
	rm second.dwo
	check --debug-info --dwo second.o
	cp first.o.dwp second.o.dwp
	check --debug-info --dwo second.o
	rm -f all.a
	"$ORACLE/llvm-ar" rc all.a first.o second.o first.dwo
	check -a all.a
	check --show-sources all.a first.o
	rm first.o.dwp second.o.dwp
done
"$tool" -a first.o -o written
"$ORACLE/llvm-dwarfdump" -a first.o | diff - written

# The report about errors is another file.
printf '.section .debug_abbrev,"",@progbits\n.byte 1, 17, 0, 0, 0, 0\n.section .debug_info,"",@progbits\n.long 8\n.short 4\n.long 0\n.byte 3, 1\n' |
	"$ORACLE/llvm-mc" -triple=x86_64 -filetype=obj -o wrong.o
! "$ORACLE/llvm-dwarfdump" --verify-json=expected-report wrong.o > expected
! "$tool" --verify-json=report wrong.o > output
diff expected output
diff expected-report report

# What is not supported says so.
! "$tool" --statistics first.o 2> errors
grep -q "not supported" errors
