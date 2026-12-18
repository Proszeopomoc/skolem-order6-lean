#!/bin/bash
cd .
for i in $(cat ids$1); do
  [ -f certs/Beat$i.lean ] || python3 gen.py $i >> gen$1.log 2>&1
  out=$(cd ../../lean && LEAN_PATH=$PWD/build /opt/lean/lean-4.34.1-linux/bin/lean ./certs/Beat$i.lean 2>&1)
  if echo "$out" | grep -q "depends on axioms: \[propext, Classical.choice, Quot.sound\]" && ! echo "$out" | grep -q "error"; then echo "PASS $i" >> lean$1.log; else echo "FAIL $i $out" >> lean$1.log; fi
done
echo DONE >> lean$1.log
