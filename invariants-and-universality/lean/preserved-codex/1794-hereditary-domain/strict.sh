#!/bin/bash
set -euo pipefail
export LEAN_NUM_THREADS=2
export LEAN_PATH="$PWD/clean:$LEAN_PATH"
cd src
: > ../verified/strict.tsv
while read -r m; do
  lean -j2 --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o "../clean/$m.olean" "$m.lean" > "../verified/$m.log" 2>&1
  printf '%s\t0\n' "$m" >> ../verified/strict.tsv
done < ../order
leanchecker --fresh --verbose IUFullNameProducer1794 > ../verified/IUFullNameProducer1794.fresh 2>&1
grep -Fxq "replaying IUFullNameProducer1794 with --fresh" ../verified/IUFullNameProducer1794.fresh
printf 'fresh\tIUFullNameProducer1794\t0\n' > ../verified/fresh.tsv
