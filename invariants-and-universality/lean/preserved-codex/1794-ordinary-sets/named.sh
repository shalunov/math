#!/bin/bash
set -euo pipefail
export LEAN_NUM_THREADS=2
export LEAN_PATH="$PWD/clean:$LEAN_PATH"
cd src
: > ../verified/named.tsv
while read -r m; do
  leanchecker --verbose "$m" > "../verified/$m.kernel" 2>&1
  grep -Fxq "replaying $m" "../verified/$m.kernel"
  printf '%s\t0\n' "$m" >> ../verified/named.tsv
done < ../order
