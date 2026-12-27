#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p receipts
source ./env
exec >receipts/strict.log 2>&1
set -x
lean --version
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
test "$(head -1 ../packages.tsv | cut -f3)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
test "$(git hash-object ../Choice-on-Quotients.tex)" = 63ec319ed6295e03f9e68cec7e45691162bf90e3
sha256sum ../mathlib/Mathlib/Basic/ExistsUnique.lean ../mathlib/.lake/build/lib/lean/Mathlib/Basic/ExistsUnique.olean ../packages.tsv ../Choice-on-Quotients.tex
sha256sum env verify.sh bind.py modules.txt sources.tsv CheckArbitrary.lean IU631A*.lean
python3 bind.py imports >receipts/imports.tsv
sha256sum receipts/imports.tsv
mapfile -t mods <modules.txt
for m in "${mods[@]}"; do
  lean "${flags[@]}" -o "$m.olean" "$m.lean"
  sha256sum "$m.lean" "$m.olean"
done
echo 'Strict exit 0'
python3 bind.py >receipts/closure.tsv
sha256sum receipts/closure.tsv
lean "${flags[@]}" CheckArbitrary.lean >receipts/fresh.log 2>&1
echo 'Fresh exit 0'
leanchecker --verbose "${mods[@]}" >receipts/kernel.log 2>&1
echo 'Kernel exit 0'
sha256sum receipts/kernel.log receipts/fresh.log
python3 bind.py | cmp - receipts/closure.tsv
echo 'Bound sources and objects unchanged'
