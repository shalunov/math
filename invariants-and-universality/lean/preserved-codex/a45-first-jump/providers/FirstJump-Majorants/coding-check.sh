#!/usr/bin/env bash
# Optional adapter. All outputs remain outside the supplied Coding package.
set -euo pipefail
source "$(dirname "$0")/env.sh"
cd "$ROOT"
out=build/receipt
mkdir -p .coding/stock .coding/build/FirstJump/{Coding,Majorants} "$out"
export LEAN_PATH="$PWD/.coding/build:$LEAN_PATH"
mapfile -t cr < coding-targets
case "${1:-all}" in
  build|all)
    : "${FJM_CODING_ARCHIVE:?Provide the private Coding archive path}"
    : "${FJM_JPCUBE:?Provide the pinned public marked/JPCube.lean path}"
    python3 - <<'PY'
import os, pathlib, tarfile, hashlib
from pathlib import Path
a = Path(os.environ["FJM_CODING_ARCHIVE"])
j = Path(os.environ["FJM_JPCUBE"])
def check(p, h):
    if hashlib.sha256(p.read_bytes()).hexdigest() != h:
        raise SystemExit("Digest mismatch for " + str(p))
check(a,"e3877cb1a4ec2202be0f927b763f0fd7a4c93c0198549a34923c6a1bfff7b6ef")
check(j,"8261f889d11e866751ec2d2d7079f4cfc05121250ce53c56468bbb2ea7ec7c13")
Path(".coding/stock/JPCube.lean").write_bytes(j.read_bytes())
with tarfile.open(a) as f:
    for k in ["FirstJump/Coding/"+n+".lean" for n in ["Hilbert","Analytic","Schedule"]] + [
            "evidence/Providers.sha256","evidence/Objects.sha256"]:
        p=Path(".coding/upstream",k)
        p.parent.mkdir(parents=True,exist_ok=True)
        p.write_bytes(f.extractfile("FirstJump-Coding/"+k).read())
PY
    cp build/FirstJump/Majorants.olean .coding/build/FirstJump/
    cp build/FirstJump/Majorants/*.olean .coding/build/FirstJump/Majorants/
    (cd .coding
     lean -j2 -DwarningAsError=true -R stock -o build/JPCube.olean stock/JPCube.lean
     grep JPCube upstream/evidence/Providers.sha256 | sha256sum -c -
     for n in Hilbert Analytic Schedule; do
       (cd upstream
        lean -j2 -DwarningAsError=true -o "$ROOT/.coding/build/FirstJump/Coding/$n.olean" "FirstJump/Coding/$n.lean")
     done
     grep -E '(Schedule|Analytic|Hilbert)\.olean' upstream/evidence/Objects.sha256 | sha256sum -c -)
    lean -DwarningAsError=true -o .coding/build/FirstJump/Majorants/Coding.olean FirstJump/Majorants/Coding.lean
    ;;
esac
case "${1:-all}" in
  named|all)
    sha256sum .coding/build/JPCube.olean .coding/build/FirstJump/Coding/*.olean \
      .coding/build/FirstJump/Majorants/Coding.olean > "$out/CodingObjects.sha256"
    {
      echo "import FirstJump.Majorants.Coding"
      echo "#check FirstJump.Majorants.Family.codingField"
      for t in "${cr[@]}"; do echo "#check $t"; echo "#print axioms $t"; done
    } >.coding/Client.lean
    lean -DwarningAsError=true .coding/Client.lean > "$out/CodingSignatures.txt"
    test "$(grep -Fc "depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/CodingSignatures.txt")" = 4
    LEAN_NUM_THREADS=1 leanchecker --verbose FirstJump.Majorants.Coding >"$out/CodingNamed.txt" 2>&1
    echo "Named kernel replay exit 0" >>"$out/CodingNamed.txt"
    ;;
esac
case "${1:-all}" in
  independent|all)
    leanexport FirstJump.Majorants.Coding -- "${cr[@]}" >.coding/terms.ndjson
    sha256sum .coding/terms.ndjson > "$out/CodingTerms.sha256"
    python3 inspect_export.py coding-targets .coding/terms.ndjson > "$out/CodingRoots.tsv"
    sed 's|build/terms.ndjson|.coding/terms.ndjson|' nanoda.json >.coding/nanoda.json
    nanoda_bin .coding/nanoda.json > "$out/CodingIndependent.txt" 2>&1
    echo "Nanoda replay exit 0" >> "$out/CodingIndependent.txt"
    ;;
esac
if [[ "${1:-all}" == all ]]; then
  for f in CodingObjects.sha256 CodingSignatures.txt CodingNamed.txt CodingTerms.sha256 CodingRoots.tsv CodingIndependent.txt; do
    cmp "$out/$f" "evidence/$f"
  done
fi
