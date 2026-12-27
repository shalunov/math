#!/usr/bin/env bash
# Call from the extracted package root with stock 4.35.0 on PATH.
# All outputs go to a fresh directory. Original receipts are untouched.
set -euo pipefail
lean --version | grep -F eb6cafb7290e8bd5f2937522d8d804f58f02bafc
sha256sum -c SHA256SUMS
dest=$(mktemp -d)
echo "Fresh output directory $dest"
export LEAN_PATH="$dest"
tail -n +2 pins/public-closure.tsv | cut -f1 | while read -r module; do
  flags=()
  if [[ "$module" = IU823Scope ]]; then flags+=(-Dlinter.unusedVariables=false); fi
  lean --trust=0 -DwarningAsError=true -j2 "${flags[@]}" -R providers -o "$dest/$module.olean" "providers/$module.lean"
done
tail -n +2 evidence/source-order.tsv | cut -f1 | while read -r module; do
  lean --trust=0 -j2 -DwarningAsError=true -R src -o "$dest/$module.olean" "src/$module.lean" > "$dest/$module.strict" 2>&1
  leanchecker -v "$module" > "$dest/$module.kernel" 2>&1
  cat "$dest/$module.kernel"
done
grep -E "depends on axioms|does not depend on any axioms" "$dest/IU891Audit.strict"
