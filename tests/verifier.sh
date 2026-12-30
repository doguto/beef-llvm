# The verifier accepts and rejects the same inputs as upstream's, for the same reasons, apart from those listed.
for list in tests/verifier/*.txt; do
	scripts/compare-verifier.py "$list"
done
