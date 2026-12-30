# Parsing and printing upstream's tests gives the same text as upstream, apart from the files listed.
for list in tests/ir-text/*.txt; do
	scripts/compare-ir.py "$list"
done
