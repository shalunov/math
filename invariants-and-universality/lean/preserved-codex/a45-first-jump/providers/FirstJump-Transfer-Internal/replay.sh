#!/usr/bin/env bash
# Rebuild the internal Transfer and its exact private Minima dependency.
set -euo pipefail
cd "$(dirname "$0")"
export OUT="${OUT:-recheck}"
out="$OUT"
mkdir -p "$out/oleans/FirstJump/Transfer/Internal"
: "${A43:?Set A43 to the absolute path of the pinned public A.4.3 build}"
root="$PWD"
source "$A43/env.sh"
cd "$root"
export LEAN_PATH="$PWD/$out/oleans:$RROOT/build"
export LEAN_NUM_THREADS=2
lean --version | tee "$out/Lean.txt"
grep -q 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' "$out/Lean.txt"
if [[ -r SHA256SUMS ]]; then sha256sum --quiet -c SHA256SUMS; fi
(cd "$RROOT"; sha256sum --quiet -c "$root/receipts/Providers.sha256")
if grep -Enrw 'sorry|admit|axiom|unsafe|opaque|native_decide' FirstJump Replay.lean; then
  echo "Proof source scan failed" >&2
  exit 1
fi
./build-minima.sh
(
  for mod in Arithmetic Intervals Cover Greedy Effective Threshold Transport Mesh Clock Bad Grid Charges Mass Hit Tests Affine Interpolate Search Rational Limits Round Provider Trace Metric Continuity Endpoint; do
    file="FirstJump/Transfer/Internal/$mod"
    lean -j2 -DwarningAsError=true -o "$out/oleans/$file.olean" "$file.lean"
    echo "OK $file"
  done
  lean -j2 -DwarningAsError=true -o "$out/oleans/FirstJump/Transfer/Internal.olean" FirstJump/Transfer/Internal.lean
  echo 'OK FirstJump/Transfer/Internal'
) | tee "$out/Build.txt"
lean -j2 -DwarningAsError=true -o "$out/oleans/Replay.olean" Replay.lean > "$out/Client.txt"
( cd "$out/oleans"; sha256sum FirstJump/Transfer/Internal/*.olean FirstJump/Transfer/Internal.olean Replay.olean ) > "$out/Objects.sha256"
LEAN_NUM_THREADS=1 leanchecker --verbose FirstJump.Transfer.Internal Replay > "$out/Named.txt" 2>&1
echo 'Named kernel replay exit 0' >> "$out/Named.txt"
lean -DwarningAsError=true --run InternalKernel.lean "$out" --replay > "$out/Kernel.txt" 2>&1
tail -1 "$out/Kernel.txt"
for name in Lean.txt Build.txt Client.txt Objects.sha256 Minima.sha256 Kernel.txt terms.tsv; do
  if [[ "$out" != receipts && -r "receipts/$name" ]]; then cmp "$out/$name" "receipts/$name"; fi
done
if [[ "$out" != receipts && -r receipts/Named.txt ]]; then
  diff -u <(sort receipts/Named.txt) <(sort "$out/Named.txt")
fi
if [[ "${1:-}" == --stock-fresh ]]; then
  LEAN_NUM_THREADS=1 leanchecker --fresh --verbose Replay > "$out/StockFresh.txt" 2>&1
  echo 'Stock empty kernel replay exit 0' >> "$out/StockFresh.txt"
  tail -1 "$out/StockFresh.txt"
fi
