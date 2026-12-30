#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
export LEAN_PATH="$FJROOT/build:$RROOT/build"
sha256sum --quiet -c provider-sources.sha256
mkdir -p build/model-providers build/FirstJump/{Transfer/Internal,Majorants}
function check_provider () {
  echo "$1"
  lean -j2 -DwarningAsError=true -o "$FJROOT/build/$1.olean" "$1.lean"
}
if [[ "${1:-all}" != majorants ]]; then
  mkdir -p deps/FirstJump-Transfer-Internal
  cp -a providers/FirstJump-Transfer-Internal/. deps/FirstJump-Transfer-Internal/
  (
    cd deps/FirstJump-Transfer-Internal
    sha256sum --quiet -c SHA256SUMS
    (cd "$RROOT"; sha256sum --quiet -c "$DROOT/FirstJump-Transfer-Internal/receipts/Providers.sha256")
    (cd "$FJROOT/build"; sha256sum --quiet -c "$DROOT/FirstJump-Transfer-Internal/receipts/Minima.sha256")
    for m in Arithmetic Intervals Cover Greedy Effective Threshold Transport Mesh Clock Bad Grid Charges Mass Hit Tests Affine Interpolate Search Rational Limits Round Provider Trace Metric Continuity Endpoint; do
      check_provider FirstJump/Transfer/Internal/"$m"
    done
    check_provider FirstJump/Transfer/Internal
    lean -j2 -DwarningAsError=true -o "$FJROOT/build/Replay.olean" Replay.lean >"$FJROOT/build/model-providers/TransferCheck.txt"
    cmp "$FJROOT/build/model-providers/TransferCheck.txt" receipts/Client.txt
    (cd "$FJROOT/build"; sha256sum --quiet -c "$DROOT/FirstJump-Transfer-Internal/receipts/Objects.sha256")
  )
fi
if [[ "${1:-all}" != transfer ]]; then
  mkdir -p deps/FirstJump-Majorants-Internal
  cp -a providers/FirstJump-Majorants-Internal/. deps/FirstJump-Majorants-Internal/
  (
    cd deps/FirstJump-Majorants-Internal
    sha256sum --quiet -c SHA256SUMS sources.sha256
    (cd "$RROOT"; sha256sum --quiet -c "$DROOT/FirstJump-Majorants-Internal/evidence/ProviderObjects.sha256")
    (cd "$FJROOT"; sha256sum --quiet -c deps/FirstJump-Coding-Internal/internal/evidence/Objects.sha256)
    while read -r m; do check_provider FirstJump/Majorants/"$m"; done <modules
    lean -j2 -DwarningAsError=true Receiver.lean >"$FJROOT/build/model-providers/MajorantsCheck.txt"
    cmp "$FJROOT/build/model-providers/MajorantsCheck.txt" evidence/Receiver.txt
    (cd "$FJROOT"; sha256sum --quiet -c deps/FirstJump-Majorants-Internal/evidence/Objects.sha256)
  )
fi
