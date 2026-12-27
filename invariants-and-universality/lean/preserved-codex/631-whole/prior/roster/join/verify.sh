#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p receipts
export LEAN_NUM_THREADS=1
export LEAN_PATH="$PWD:$PWD/..:$PWD/../../src:$LEAN_PATH"
exec > receipts/compile.log 2>&1
set -x
lean --version
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
test "$(head -1 ../../packages.tsv | cut -f3)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
sha256sum *.lean category.tsv ../*.lean ../../src/*.lean ../../Choice-on-Quotients.tex
opts=(--trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
while IFS=$'\t' read -r rev path file blob sha; do
  test "$(git hash-object "$file")" = "$blob"
  test "$(sha256sum "$file" | cut -c1-64)" = "$sha"
  lean "${opts[@]}" -o "${file%.lean}.olean" "$file"
done < category.tsv
modules=(IU631Overwrite IU631Reverse IU631Vertical IU631Compare IU631Law IU631Conclusion)
for module in "${modules[@]}"; do
  lean "${opts[@]}" -o "$module.olean" "$module.lean"
done
echo "All new modules compiled, exit 0"
lean "${opts[@]}" CheckConclusion.lean > receipts/import.log 2>&1
echo "Fresh client passed, exit 0"
leanchecker --verbose "${modules[@]}" > receipts/kernel.log 2>&1
echo "All named modules replayed, exit 0"
python3 verify_receipts.py > receipts/check.log 2>&1
echo "Receipt audit passed, exit 0"
