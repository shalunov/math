#!/usr/bin/env bash
# Check only new modules against the exact recorded warm objects.
set -euo pipefail
pkg="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
[[ $# == 3 ]] || { echo 'usage: replay-warm.sh RETAINED_UPSTREAM_DIR RK_DONOR_DIR MATHLIB_PARENT_DIR' >&2; exit 2; }
upstream="$(realpath -e "$1")"
rk="$(realpath -e "$2")"
dep="$(realpath -e "$3")"
[[ "$(lean --version)" == "$(cat "$pkg/receipts/Lean.txt")" ]] || { echo 'Wrong Lean version; refusing replay' >&2; exit 2; }
command -v leanchecker >/dev/null
(cd "$pkg"; sha256sum -c MANIFEST.sha256)
(cd "$upstream"; sha256sum -c "$pkg/receipts/Book.sha256")
(cd "$rk"; sha256sum -c "$pkg/receipts/KU.sha256")
(cd "$dep"; sha256sum -c "$pkg/receipts/MathlibPin.sha256")
mathlib="$dep/deps/mathlib"
[[ "$(git -C "$mathlib" rev-parse HEAD)" == 56a005855ea17e0b0958f73ec801ae140b0a1679 ]] || { echo 'Wrong Mathlib pin; refusing replay' >&2; exit 2; }
export LEAN_PATH="$upstream/build:$rk/objects:$mathlib/.lake/build/lib/lean"
for folder in "$mathlib"/.lake/packages/*/.lake/build/lib/lean; do
    [[ -d "$folder" ]] && LEAN_PATH="$LEAN_PATH:$folder"
done
copy="$(mktemp -d "${TMPDIR:-/tmp}/kw53-replay.XXXXXXXX")"
cp -a "$pkg"/. "$copy/"
echo "Replay working directory: $copy"
(cd "$copy"; bash verify.sh)
echo "New receipts are in $copy/receipts; original records were not modified."
