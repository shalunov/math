#!/usr/bin/env bash
# Optional downstream reproduction on a clean extraction, using stock Lean.
# This script was not used to generate the retained receipts.
set -euo pipefail
cd "$(dirname "$0")/.."
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
sha256sum -c SHA256SUMS-ALL
test ! -e obj && test ! -e extension/obj || { echo 'fresh extraction required'; exit 1; }
export LEAN_PATH="$PWD/obj:$PWD/deps:$PWD/extension/public"
mkdir obj
while IFS=$'\t' read -r n path blob sha deps; do
  d=extension/public
  if test -f "deps/$n.lean"; then d=deps; fi
  test ! -e "$d/$n.olean"
  (cd "$d" && lean -t0 -o "$n.olean" "$n.lean")
done <extension/closure.tsv
while read -r n; do
  lean -R src -t0 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "obj/$n.olean" "src/$n.lean"
done < modules.txt
# Run new receipts under a separate directory to preserve the originals.
cd extension
mkdir reproduction
# Run the verifier with the new log paths in a scratch copy of the script.
sed -e 's|>logs/|>reproduction/logs/|g' -e 's|sha256sum logs/|sha256sum reproduction/logs/|g' -e 's|mkdir -p obj logs|mkdir -p obj reproduction/logs|' check.sh > check-fresh.sh
bash check-fresh.sh
