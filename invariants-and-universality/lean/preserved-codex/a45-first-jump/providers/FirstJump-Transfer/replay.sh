#!/usr/bin/env bash
# Rebuild with the pinned edition XII dependencies on LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
out="${OUT:-recheck}"
mkdir -p "$out/oleans/FirstJump/Transfer"
if [[ -n "${A43:-}" ]]; then
  root="$(pwd)"
  source "$A43/env.sh"
  cd "$root"
fi
: "${LEAN_PATH:?Use A43=/path/to/a43-relative-randomness or export LEAN_PATH}"
export LEAN_PATH="$PWD/$out/oleans:$LEAN_PATH"
export LEAN_NUM_THREADS=2
lean --version | tee "$out/Lean.txt"
grep -q 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' "$out/Lean.txt"
if [[ -r SHA256SUMS ]]; then sha256sum --quiet -c SHA256SUMS; fi
if [[ -n "${A43:-}" && -r receipts/Providers.sha256 ]]; then
  here="$(pwd)"
  (cd "$A43"; sha256sum --quiet -c "$here/receipts/Providers.sha256")
fi
if grep -nER '(^|[^[:alnum:]_])(axiom|sorry|admit|unsafe|opaque|native_decide)([^[:alnum:]_]|$)' FirstJump Replay.lean; then
  echo 'Proof source scan failed' >&2
  exit 1
fi
OUT="$out" ./build-minima.sh
(
  for mod in Cover Comparison Windows Distribution Dyadic Rational Tape Names Effective Interpolation; do
    file="FirstJump/Transfer/$mod"
    lean -j2 -DwarningAsError=true -o "$out/oleans/$file.olean" "$file.lean"
    echo "OK $file"
  done
  lean -j2 -DwarningAsError=true -o "$out/oleans/FirstJump/Transfer.olean" FirstJump/Transfer.lean
  echo 'OK FirstJump/Transfer'
) | tee "$out/Build.txt"
lean -j2 -DwarningAsError=true Replay.lean > "$out/Client.txt"
( cd "$out/oleans"; sha256sum FirstJump/Transfer.olean FirstJump/Transfer/*.olean ) > "$out/Objects.sha256"
LEAN_NUM_THREADS=1 leanchecker --verbose FirstJump.Transfer > "$out/Named.txt" 2>&1
echo 'Named kernel replay exit 0' >> "$out/Named.txt"
lean -DwarningAsError=true --run TransferKernel.lean "$out" --replay > "$out/Kernel.txt" 2>&1
tail -1 "$out/Kernel.txt"
for name in Lean.txt Build.txt Client.txt Objects.sha256 Minima.sha256 Kernel.txt terms.tsv; do
  if [[ "$out" != receipts && -r "receipts/$name" ]]; then cmp "$out/$name" "receipts/$name"; fi
done
if [[ "$out" != receipts && -r receipts/Named.txt ]]; then
  diff -u <(sort receipts/Named.txt) <(sort "$out/Named.txt")
fi
