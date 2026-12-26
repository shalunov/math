#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=2
export LEAN_PATH="$PWD/final:$PWD/public"
sha256sum -c sources.sha256
lean --version | tee reports/kernel.txt
while read -r m; do
  src=$(sha256sum "$m.lean"|cut -c1-64)
  obj=$(sha256sum "final/$m.olean"|cut -c1-64)
  grep -Fxq "PASS $m $src $obj" reports/strict.txt
  echo "leanchecker -v $m" | tee -a reports/kernel.txt
  leanchecker -v "$m" 2>&1 | tee -a reports/kernel.txt
  printf 'PASS %s %s %s\n' "$m" "$src" "$obj" | tee -a reports/kernel.txt
done < new-order.txt
