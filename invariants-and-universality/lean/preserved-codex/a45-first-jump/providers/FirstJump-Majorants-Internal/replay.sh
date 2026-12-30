#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
sha256sum --quiet -c SHA256SUMS
case "${1:-all}" in
  cold) python3 providers.py; export FIRSTJUMP_PROVIDERS="$PWD/build/cold/build"; bash build.sh; bash check.sh all ;;
  all) bash build.sh; bash check.sh all ;;
  core) bash build.sh core; exit 0 ;;
  build) bash build.sh; exit 0 ;;
  named|signatures|independent|fresh) bash check.sh "$1"; exit 0 ;;
  *) echo "Expected all, cold, core, build, signatures, named, independent or fresh" >&2; exit 2 ;;
esac
for file in Lean.txt Receiver.txt Objects.sha256 Signatures.txt Independent.txt Terms.sha256 Roots.tsv Fresh.txt; do
  cmp "build/receipt/$file" "evidence/$file"
done
cmp <(LC_ALL=C sort build/receipt/Named.txt) <(LC_ALL=C sort evidence/Named.txt)
echo "All proof checks and named receipts match."
