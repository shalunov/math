#!/usr/bin/env bash
# Private statement comparison. Both upstream checkouts remain read-only.
set -euo pipefail
umask 077
rr=$(realpath "${1:?path to pinned a43-relative-randomness}")
min=$(realpath "${2:?path to extracted FirstJump-Minima-Internal}")
cd "$(dirname "$0")"
audit=$PWD
source "$rr/env.sh"
external="$LEAN_PATH"
export LEAN_NUM_THREADS=2
lean --version | grep -F eb6cafb7290e8bd5f2937522d8d804f58f02bafc
test "$(git -C "$DROOT/mathlib" rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
sha256sum --quiet -c SHA256SUMS
(cd "$min"; sha256sum --quiet -c "$audit/evidence/MinimaInputs.sha256"; sha256sum --quiet -c SHA256SUMS)
(cd "$RROOT"; sha256sum --quiet -c "$audit/evidence/PublicInputs.sha256"; sha256sum --quiet -c "$min/ProviderObjects.sha256")
if grep -Enw 'sorry|admit|axiom|unsafe|opaque|native_decide' FirstJump/*.lean; then exit 1; fi
mkdir -p check/{RR,FirstJump/Minima/Internal,receipts}
for file in "$RROOT"/build/RR/*.olean; do
  dst="check/RR/${file##*/}"
  if [[ ! -e "$dst" && "$dst" != check/RR/ModelDegreeGraph.olean ]]; then ln -s "$file" "$dst"; fi
done
if [[ ! -e check/RR/ModelDegreeGraph.olean ]]; then
  if [[ -e "$RROOT/build/RR/ModelDegreeGraph.olean" ]]; then
    cp "$RROOT/build/RR/ModelDegreeGraph.olean" check/RR/
  else
    (cd "$RROOT"; LEAN_PATH="$RROOT/build" lean -j2 -DwarningAsError=true \
      -o "$audit/check/RR/ModelDegreeGraph.olean" RR/ModelDegreeGraph.lean)
  fi
fi
export LEAN_PATH="$audit/check:$RROOT/build"
for m in Basic Null Presentation Split Count Pair Sections Random Rank Approximation Jump Chain; do
  target="FirstJump/Minima/Internal/$m"
  if [[ ! -e "check/$target.olean" ]]; then
    if [[ -e "$min/build/$target.olean" ]]; then
      cp "$min/build/$target.olean" "check/$target.olean"
    else
      (cd "$min"; lean -j2 -DwarningAsError=true -o "$audit/check/$target.olean" "$target.lean")
    fi
  fi
done
(cd check
  grep '/Internal/.*\.olean$' "$min/evidence/Objects.sha256" | sed 's#  build/#  #' | sha256sum -c -
  grep '/RR/ModelDegreeGraph.olean' "$RROOT/evidence/LocalObjects.sha256" | sed 's#  build/#  #' | sha256sum -c -
) >check/receipts/Matched.txt
lean -j2 -DwarningAsError=true -o check/FirstJump/StatementAudit.olean FirstJump/StatementAudit.lean >check/receipts/Internal.txt
LEAN_NUM_THREADS=1 leanchecker --verbose FirstJump.StatementAudit >check/receipts/InternalNamed.txt 2>&1
echo 'Named kernel replay exit 0' >>check/receipts/InternalNamed.txt
export LEAN_PATH="$audit/check:$external"
lean -j2 -DwarningAsError=true -o check/FirstJump/OrdinaryStatementAudit.olean FirstJump/OrdinaryStatementAudit.lean >check/receipts/Ordinary.txt
LEAN_NUM_THREADS=1 leanchecker --verbose FirstJump.OrdinaryStatementAudit >check/receipts/OrdinaryNamed.txt 2>&1
echo 'Named kernel replay exit 0' >>check/receipts/OrdinaryNamed.txt
python3 generate-replay.py "$min"
(cd check; sha256sum --quiet -c ../evidence/Objects.sha256)
lean -j2 -DwarningAsError=true --run check/AuditReplay.lean check/receipts --replay >check/receipts/CombinedKernel.txt 2>&1
for file in check/receipts/*; do cmp "$file" "evidence/${file##*/}"; done
tail -1 check/receipts/CombinedKernel.txt
