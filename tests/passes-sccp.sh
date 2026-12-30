# sccp changes upstream's tests in the same way as upstream, apart from the files listed.
for list in tests/passes/sccp*.txt; do
	scripts/compare-passes.py "$list"
done
