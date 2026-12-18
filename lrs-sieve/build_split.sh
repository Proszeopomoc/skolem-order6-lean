#!/usr/bin/env bash
# Check a multi-prime (split) certificate: ./build_split.sh NewHardE10000 [jobs]
# Builds the library, then the certificate's chunks in parallel, then Main.
# NewHardE10000: about 28 min with 2 jobs, about 1.2 GB per job.
set -euo pipefail
n=${1:-NewHardE1000c}; jobs=${2:-2}
cd "$(dirname "$0")/lean"
mkdir -p build/LrsSieve "build/$n"
export LEAN_PATH="$PWD/build"
for m in Ops Power Sieve SieveCRT; do
  [ -f "build/LrsSieve/$m.olean" ] || lean -o "build/LrsSieve/$m.olean" "LrsSieve/$m.lean"
done
lean -o "build/$n/Cert.olean" "split/$n/Cert.lean"
ls split/$n/Chunk*.lean | xargs -P "$jobs" -I{} sh -c 'f={}; lean -o "build/'"$n"'/$(basename $f .lean).olean" "$f" || { echo "FAIL $f"; exit 255; }'
lean "split/$n/Main.lean"
