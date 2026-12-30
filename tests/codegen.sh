# Programs print the same whether bllc or llc compiles them, and upstream's tests compile, apart from the files listed.
scripts/compare-codegen.py programs tests/codegen/*.ll
scripts/compare-codegen.py random 1 100
scripts/compare-codegen.py compile tests/codegen/x86.txt
