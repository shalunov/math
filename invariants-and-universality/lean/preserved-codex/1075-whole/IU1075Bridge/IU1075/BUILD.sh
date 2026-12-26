#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
test "$(lean -g)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
sha256sum --check SHA256SUMS
mkdir rebuild
export LEAN_PATH="$PWD/rebuild:$PWD/warm:${LEAN_PATH:?set stock Lean path}"
export LEAN_NUM_THREADS=1
while read -r n; do
  rel="${n//./\/}"
  mkdir -p "$(dirname "rebuild/$rel.olean")"
  lean -t0 -j1 -R providers -o "rebuild/$rel.olean" "providers/$rel.lean"
done < nominal.txt
strict=(-t0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -Ddebug.skipKernelTC=false)
while read -r n; do
  lean "${strict[@]}" -R new -o "rebuild/$n.olean" "new/$n.lean"
done < order-new.txt
while read -r n; do
  leanchecker -v "$n"
done < order-new.txt
for report in statements expanded definitions module-audit; do
  lean "${strict[@]}" --stdin < "receipts/$report.in" > "rebuild/$report.log"
done
