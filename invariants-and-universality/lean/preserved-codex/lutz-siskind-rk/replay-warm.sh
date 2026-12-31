#!/usr/bin/env bash
# Optional replay of the two new application modules only, preserving original receipts.
set -euo pipefail
pkg="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
[[ $# == 3 ]] || { echo 'usage: replay-warm.sh DONOR_RELEASE_DIR RETAINED_UPSTREAM_DIR MATHLIB_PARENT_DIR' >&2; exit 2; }
donor="$(realpath -e "$1")"
upstream="$(realpath -e "$2")"
dep="$(realpath -e "$3")"
[[ "$(lean --version)" == "$(cat "$pkg/receipts/Version.txt")" ]] || { echo 'Wrong Lean version; refusing replay' >&2; exit 2; }
command -v leanchecker >/dev/null
# Every recorded input must match before any new source check. No fetch, build, or cache setup.
(cd "$pkg"; sha256sum -c MANIFEST.sha256)
(cd "$donor"; sha256sum -c "$pkg/receipts/DonorObjects.sha256")
(cd "$upstream"; sha256sum -c "$pkg/receipts/Reused.sha256"; sha256sum -c "$pkg/receipts/ReusedSources.sha256")
(cd "$dep"; sha256sum -c "$pkg/receipts/MathlibPin.sha256"; sha256sum -c "$pkg/receipts/Inputs.sha256")
mathlib="$dep/deps/mathlib"
[[ "$(git -C "$mathlib" rev-parse HEAD)" == 56a005855ea17e0b0958f73ec801ae140b0a1679 ]] || { echo 'Wrong Mathlib pin; refusing replay' >&2; exit 2; }
export LEAN_PATH="$donor/objects:$upstream/build:$mathlib/.lake/build/lib/lean"
for folder in "$mathlib"/.lake/packages/*/.lake/build/lib/lean; do
    [[ -d "$folder" ]] && LEAN_PATH="$LEAN_PATH:$folder"
done
copy="$(mktemp -d "${TMPDIR:-/tmp}/rk-applications-replay.XXXXXXXX")"
cp -a "$pkg"/. "$copy/"
echo "Replay working directory: $copy"
(cd "$copy"; bash verify.sh Question4; bash verify.sh Baire)
echo "New replay receipts are in $copy/receipts; originals were not modified."
