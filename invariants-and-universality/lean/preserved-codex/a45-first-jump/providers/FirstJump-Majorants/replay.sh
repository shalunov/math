#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-all}" in
  all) bash build.sh; bash check.sh all ;;
  build) bash build.sh; exit 0 ;;
  named|signatures|independent) bash check.sh "$1"; exit 0 ;;
  *) echo "Expected all, build, signatures, named or independent" >&2; exit 2 ;;
esac
for file in Lean.txt Signatures.txt Independent.txt Terms.sha256 Roots.tsv; do
  cmp "build/receipt/$file" "evidence/$file"
done
cmp <(LC_ALL=C sort build/receipt/Named.txt) <(LC_ALL=C sort evidence/Named.txt)
echo "All proof checks and named receipts match."
