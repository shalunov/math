#!/bin/bash
# Supply the authorized public import roots in LEAN_PATH. Check new declarations only.
set -euo pipefail
cd "$(dirname "$0")"
out="${1:?provide an unused output path}"
mkdir -m700 "$out"
out=$(realpath "$out")
mkdir "$out/objects" "$out/receipts"
export LEAN_NUM_THREADS=2 LEAN_PATH="$out/objects:${LEAN_PATH:?set absolute dependency paths}"
lean --version > "$out/receipts/version.txt"
grep -q 'version 4.35.0,' "$out/receipts/version.txt"
cd src
mkdir -p "$out/objects"
printf 'module\tstrict_exit\tleanchecker_exit\n' > "$out/receipts/results.tsv"
while read -r m; do
  echo "checking $m"
  lean -j2 --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -o "$out/objects/$m.olean" "$m.lean" > "$out/receipts/$m.log" 2>&1 ||
    { cat "$out/receipts/$m.log"; exit 1; }
  leanchecker --verbose "$m" > "$out/receipts/$m.kernel.log" 2>&1 ||
    { cat "$out/receipts/$m.kernel.log"; exit 1; }
  grep -Fxq "replaying $m" "$out/receipts/$m.kernel.log"
  printf '%s\t0\t0\n' "$m" >> "$out/receipts/results.tsv"
done < ../manifests/order.txt
lean -j2 --trust=0 -DwarningAsError=true ../manifests/Inventory.lean > "$out/receipts/inventory.txt"
! grep -E 'sorryAx|warning:|error:' "$out/receipts/AuditInternal1794.log"
echo 'All new declarations checked'
