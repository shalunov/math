#!/usr/bin/env bash
# Check the new result using existing, pinned warm donor objects.
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
sha256sum --quiet -c SHA256SUMS
sha256sum --quiet -c evidence/NewSources.sha256
lean --version | grep -F eb6cafb7290e8bd5f2937522d8d804f58f02bafc
test "$(git -C "$ML" rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
(cd "$ML/.lake/build/lib/lean";tail -n +70 "$JROOT/evidence/Inventory.txt" | sha256sum -c --quiet -)
(cd "$RR/build";awk -F '\t' '$1=="retained"{print $6"  "$2".olean"}' "$JROOT/evidence/Inventory.txt" | sha256sum -c --quiet -)
(cd "$DONOR_DIR";sed 's|  build/|  |' "$JROOT/evidence/DonorObjects.sha256" | sha256sum -c --quiet -)
test "$(wc -l < evidence/Compiled.tsv)" -eq 52
test ! -s evidence/Pending.txt
if grep -nEw 'sorry|admit|unsafe|opaque|axiom|native_decide' proof/Jaffe/*.lean proof/*.lean;then exit 1;fi
mkdir -p build/Jaffe
if [[ ! -e build/Jaffe/Equivalence.olean ]]; then
  (cd proof; lean -j2 -DwarningAsError=true -o ../build/Jaffe/Equivalence.olean Jaffe/Equivalence.lean)
fi
sha256sum --quiet -c evidence/NewObjects.sha256
for name in Public Statement;do
  lean -j2 -DwarningAsError=true "proof/$name.lean" >"build/$name.txt"
  cmp "evidence/$name.txt" "build/$name.txt"
done
if [[ ${1:-} == --named ]];then
  LEAN_NUM_THREADS=1 leanchecker --verbose Jaffe.Equivalence >build/Named.txt 2>&1
  echo 'Incremental named replay exit 0' >>build/Named.txt
  cmp evidence/Named.txt build/Named.txt
fi
echo 'Jaffe client, expanded statement, axioms and exact object checks passed'
