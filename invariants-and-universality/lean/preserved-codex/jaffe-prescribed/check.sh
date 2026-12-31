#!/usr/bin/env bash
# The warm Jaffe closure and the three public donor objects are required.
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
sha256sum --quiet -c SHA256SUMS
sha256sum --quiet -c evidence/NewSources.sha256
lean --version | grep -F eb6cafb7290e8bd5f2937522d8d804f58f02bafc
test "$(git -C "$ML" rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
(cd "$ML/.lake/build/lib/lean";sha256sum --quiet -c "$PROOT/evidence/Stock.sha256")
(cd "$JAFFE";sha256sum --quiet -c evidence/NewObjects.sha256;sha256sum --quiet -c evidence/DonorObjects.sha256)
(cd "$JAFFE/build";sha256sum --quiet -c "$PROOT/evidence/Retained.sha256")
while read -r h p;do test "$(git hash-object "$BOOK/$p")" = "$h";done <evidence/DonorBlobs.txt
: "${PRESCRIBED_DONORS:=$PROOT/build}"
(cd "$PRESCRIBED_DONORS";sha256sum --quiet -c "$PROOT/evidence/DonorObjects.sha256")
export LEAN_PATH="$PRESCRIBED_DONORS:$LEAN_PATH"
if grep -nEw 'sorry|admit|unsafe|opaque|axiom|native_decide' proof/JaffePrescribed/*.lean proof/*.lean;then exit 1;fi
if [[ ${1:-} == --receipts ]];then
  (cd "$PRESCRIBED_DONORS";sha256sum --quiet -c "$PROOT/evidence/NewObjects.sha256")
  echo 'Source, donor, object and evidence hashes passed.'
  exit 0
fi
mkdir -p build/JaffePrescribed
for m in Criterion Images;do
  if [[ ! -e "$PRESCRIBED_DONORS/JaffePrescribed/$m.olean" && ! -e "build/JaffePrescribed/$m.olean" ]];then
    (cd proof;lean -j2 -DwarningAsError=true -o "../build/JaffePrescribed/$m.olean" "JaffePrescribed/$m.lean")
  fi
done
while read -r h p;do
  f="$PRESCRIBED_DONORS/$p"
  if [[ ! -f "$f" ]];then f="build/$p";fi
  test "$(sha256sum "$f" | cut -d ' ' -f1)" = "$h"
done <evidence/NewObjects.sha256
for c in Public Statement;do
  lean -j2 -DwarningAsError=true "proof/$c.lean" >"build/$c.txt"
  cmp "build/$c.txt" "evidence/$c.txt"
done
if [[ ${1:-} == --named ]];then
  LEAN_NUM_THREADS=1 leanchecker --verbose JaffePrescribed.Criterion JaffePrescribed.Images >build/Named.txt 2>&1
  echo 'Named replay exit 0' >>build/Named.txt
  cmp evidence/Named.txt build/Named.txt
fi
echo 'Prescribed-field checks passed.'
