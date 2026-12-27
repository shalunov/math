#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p receipts
export LEAN_NUM_THREADS=1
export LEAN_PATH="$PWD:$PWD/../src:$LEAN_PATH"
exec > receipts/compile.log 2>&1
set -x
lean --version
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
test "$(head -1 ../packages.tsv | cut -f3)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
test "$(git hash-object ../Choice-on-Quotients.tex)" = 63ec319ed6295e03f9e68cec7e45691162bf90e3
test "$(git hash-object source-order.tsv)" = 9270c081e2de74ccde3efc75c7830d348cc6d91c
sha256sum *.lean source-order.tsv ../src/*.lean ../Choice-on-Quotients.tex
while IFS=$'\t' read -r rev blob path; do
  test "$(git hash-object "../src/${path##*/}")" = "$blob"
done < ../sources.tsv
opts=(--trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
while IFS=$'\t' read -r module path blob sha; do
  test "$(git hash-object "$module.lean")" = "$blob"
  test "$(sha256sum "$module.lean" | cut -c1-64)" = "$sha"
  lean "${opts[@]}" -o "$module.olean" "$module.lean"
done < <(sed -n '2,19p' source-order.tsv)
modules=(IU631Native IU631Roster IU631Domain IU631Category IU631Order IU631Readout IU631ThinClass IU631Escape IU631Prefix IU631Baire IU631Selection IU631Covers IU631Bank IU631Batch IU631Stages IU631Reductions IU631Pass IU631Patterns IU631Full IU631Subset IU631Slots IU631Interleave IU631Single IU631Alternate IU631Strategy IU631Iso IU631Reals IU631Tags IU631Transport IU631Witness IU631Eligible IU631Necessity IU631Language IU631Model IU631Plays IU631Determinacy IU631Original)
for module in "${modules[@]}"; do
  lean "${opts[@]}" -o "$module.olean" "$module.lean"
done
echo "All new modules compiled, exit 0"
lean "${opts[@]}" Check631FO.lean > receipts/import.log 2>&1
echo "Fresh client passed, exit 0"
leanchecker --verbose "${modules[@]}" > receipts/kernel.log 2>&1
echo "All named modules replayed, exit 0"
python3 verify_receipts.py > receipts/check.log 2>&1
echo "Receipt audit passed, exit 0"
