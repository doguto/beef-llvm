[ "$("$BLLC" --version)" = "bllc (LLVM 22.1.8 port)" ]
if "$BLLC" 2>/dev/null; then echo "bllc without arguments must fail"; exit 1; fi
