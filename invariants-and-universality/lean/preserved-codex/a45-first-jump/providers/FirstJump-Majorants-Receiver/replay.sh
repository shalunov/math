#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C
unset PYTHONOPTIMIZE
: "${FJ_INTEGRATION:?Set FJ_INTEGRATION to the built lead integration root}"
: "${FJ_MAJORANTS:?Set FJ_MAJORANTS to the built Majorants Internal root}"
: "${FJ_RR_BUILD:?Set FJ_RR_BUILD to the public A.4.3 build directory}"
: "${FJ_SHIFTED_BUILD:=$FJ_INTEGRATION/build}"
export FJ_INTEGRATION FJ_MAJORANTS FJ_RR_BUILD FJ_SHIFTED_BUILD
sha256sum --quiet -c SHA256SUMS
mkdir -p build/merged/FirstJump/Majorants build/receipts
lean --version >build/receipts/Lean.txt
cmp build/receipts/Lean.txt evidence/Lean.txt
python3 - <<'PY'
from pathlib import Path
import os, hashlib, shutil
lead=Path(os.environ['FJ_INTEGRATION']).resolve()
major=Path(os.environ['FJ_MAJORANTS']).resolve()
rr=Path(os.environ['FJ_RR_BUILD']).resolve()
shift=Path(os.environ['FJ_SHIFTED_BUILD']).resolve()
dest=Path("build/merged")
for name,root,stage in [
    ("LeadSources",lead,False),("PublicObjects",rr,False),
    ("ShiftedObjects",shift,True),
    ("LeadObjects",lead/'build',True),("MajorantObjects",major/'build',True)]:
    for line in Path("evidence",name+".sha256").read_text().splitlines():
        sha,f=line.split()
        p=root/f
        if sha!=hashlib.sha256(p.read_bytes()).hexdigest():
            raise SystemExit("Pin mismatch for "+str(p))
        if stage:
            q=dest/f
            q.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(p,q)
PY
export LEAN_PATH="$PWD/build/merged:$FJ_RR_BUILD"
for module in ReceiverGrid EstimateAdapter ShiftedAdapter; do
  path=FirstJump/Majorants/$module
  lean -j2 -DwarningAsError=true -o "build/merged/$path.olean" "$path.lean"
done
(cd build/merged && sha256sum --quiet -c ../../evidence/Objects.sha256)
function compare_step () {
  local stage="$1"
  shift
  bash check.sh "$stage"
  for file in "$@"; do cmp "build/receipts/$file" "evidence/$file"; done
  echo "$stage verified"
}
compare_step abi Receiver.txt Signatures.txt
compare_step named Named.txt
compare_step independent Independent.txt Terms.sha256 Roots.tsv
case "${1:-all}" in
  all) compare_step fresh Fresh.txt ;;
  quick) ;;
  *) echo "Expected all or quick" >&2;exit 2 ;;
esac
