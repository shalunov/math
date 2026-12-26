#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
test "$(lean --version | grep -c '4.35.0, .*eb6cafb7290e8bd5f2937522d8d804f58f02bafc')" = 1
export LEAN_NUM_THREADS=2
export LEAN_PATH="$PWD/final:$PWD/public"
mkdir -p final reports
while read -r m p b h; do
  if test "$m" = module; then continue; fi
  test -e public/"$m".olean
  test "$(git hash-object public/"$m".lean)" = "$b"
  test "$(sha256sum public/"$m".lean | cut -c1-64)" = "$h"
done <order.tsv
sha256sum -c sources.sha256
lean --version | tee reports/strict.txt
while read -r m; do
  test ! -e final/"$m".olean
  echo "lean -t0 -DwarningAsError=true -o final/$m.olean $m.lean" | tee -a reports/strict.txt
  lean -t0 -DwarningAsError=true -o "final/$m.olean" "$m.lean" 2>&1 | tee -a reports/strict.txt
  printf 'PASS %s %s %s\n' "$m" "$(sha256sum "$m".lean | cut -c1-64)" "$(sha256sum "final/$m.olean"|cut -c1-64)" | tee -a reports/strict.txt
done < new-order.txt
