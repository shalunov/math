#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ROOT=$PWD
: "${BOOK:?absolute monograph directory}" "${ML:?pinned compiled mathlib checkout}" "${DONOR_DIR:?checked object directory}" "${LEAN_BIN:?matching Lean bin directory}"
for p in "$BOOK" "$ML" "$DONOR_DIR" "$LEAN_BIN"; do
  [[ "$p" = /* && -d "$p" ]] || exit 1
done
export PATH="$LEAN_BIN:$PATH"
sha256sum --quiet -c evidence/NewSources.sha256
while read -r h p; do
  case "$p" in proof/*|evidence/*|.gitignore)
    printf '%s  %s\n' "$h" "$p" | sha256sum --quiet -c -
  esac
done < SHA256SUMS
test "$(git -C "$ML" rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
(cd "$ML/.lake/build/lib/lean"; sha256sum --quiet -c "$ROOT/evidence/Stock.sha256")
while read -r h p; do test "$(git hash-object "$BOOK/$p")" = "$h"; done < evidence/DonorBlobs.txt
(cd "$DONOR_DIR"; sha256sum --quiet -c "$ROOT/evidence/DonorObjects.sha256"; sha256sum --quiet -c "$ROOT/evidence/NewObjects.sha256")
lean --version | grep -F eb6cafb7290e8bd5f2937522d8d804f58f02bafc
echo 'Exact retained source and object hashes passed.'
if [[ ${1:-} = --named ]]; then
  export LEAN_PATH="$DONOR_DIR:$ML/.lake/build/lib/lean"
  for p in "$ML"/.lake/packages/*; do
    [[ -d "$p/.lake/build/lib/lean" ]] && LEAN_PATH="$LEAN_PATH:$p/.lake/build/lib/lean"
  done
  export LEAN_PATH LEAN_NUM_THREADS=1
  tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
  for client in Public Statement Topology; do
    lean -j2 -DwarningAsError=true "proof/$client.lean" >"$tmp/$client.txt"
    cmp "evidence/$client.txt" "$tmp/$client.txt"
  done
  leanchecker --verbose Lipecki.Radon Lipecki.Extremes Lipecki.Products Lipecki.Question >"$tmp/Named.txt" 2>&1
  echo 'Named replay exit 0' >>"$tmp/Named.txt"
  cmp evidence/Named.txt "$tmp/Named.txt"
fi
