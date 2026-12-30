#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --quiet -c SHA256SUMS
(cd ..; for d in FirstJump-Minima-Internal FirstJump-Transfer-Internal FirstJump-Majorants-Internal; do (cd "$d"; sha256sum --quiet -c SHA256SUMS); done)
bash prepare.sh
bash build.sh
bash verify.sh
for f in Client.txt Signatures.txt Roots.tsv Terms.sha256 Independent.txt Fresh.txt;do
  cmp "receipts/$f" "build/replay/$f"
done
LC_ALL=C sort receipts/Named.txt >build/replay/named.expected
LC_ALL=C sort build/replay/Named.txt >build/replay/named.actual
cmp build/replay/named.expected build/replay/named.actual
echo 'Shifted internal replay complete'
