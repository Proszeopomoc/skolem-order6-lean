#!/usr/bin/env bash
# Build the checker library and verify every certificate in lean/certs.
# Needs Lean 4.34.1 (no Mathlib) on PATH.  About 1 min per 64-bit and
# 5.5 min per 128-bit and 33 min per 256-bit certificate of order six;
# peak memory about 4.2 GB.
set -euo pipefail
cd "$(dirname "$0")/lean"
rm -rf build && mkdir -p build/LrsSieve
export LEAN_PATH="$PWD/build"
for m in Ops Power Sieve; do
  lean -o "build/LrsSieve/$m.olean" "LrsSieve/$m.lean"
  echo "PASS LrsSieve.$m"
done
for f in certs/*.lean; do
  out=$(lean "$f" 2>&1) || { echo "$out"; echo "FAIL $f"; exit 1; }
  echo "$out" | grep "depends on axioms" || true
  echo "PASS $f"
done
