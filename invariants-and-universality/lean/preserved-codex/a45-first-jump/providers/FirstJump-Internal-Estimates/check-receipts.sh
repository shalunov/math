#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out="${OUT:-$PWD/build}"
(cd "$out" && sha256sum --quiet --check "$OLDPWD/receipts/objects.sha256")
for name in atlas.log client.log direct.tsv export.sha256 named.log objects.sha256 roots.tsv terms.tsv; do
    cmp "receipts/$name" "$out/receipts/$name"
done
grep -q '^leanchecker exit 0$' "$out/receipts/imports.log"
grep -q '^Lean default kernel accepts the solution$' "$out/receipts/export.log"
grep -q '^nanoda_bin exit 0$' "$out/receipts/nanoda.log"
grep -q '^lean4lean exit 0$' "$out/receipts/lean4lean.log"
echo "Objects, named roots, statements, fresh replay and checker statuses verified"
