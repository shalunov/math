#!/usr/bin/env bash
# Replay only the two new prescribed-field modules with already-checked imports.
set -euo pipefail
pkg="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
[[ $# == 4 ]] || { echo 'usage: replay-warm.sh WARM_JAFFE_DIR MATHLIB_DIR PINNED_BOOK_DIR PRESCRIBED_DONORS_DIR' >&2; exit 2; }
export JAFFE="$(realpath -e "$1")"
export ML="$(realpath -e "$2")"
export BOOK="$(realpath -e "$3")"
export PRESCRIBED_DONORS="$(realpath -e "$4")"
# Verify every recorded predecessor/donor fingerprint before calling the original verifier.
(cd "$pkg"; sha256sum -c SHA256SUMS; sha256sum -c evidence/NewSources.sha256)
(cd "$JAFFE"; sha256sum -c evidence/NewObjects.sha256; sha256sum -c evidence/DonorObjects.sha256)
(cd "$JAFFE/build"; sha256sum -c "$pkg/evidence/Retained.sha256")
(cd "$PRESCRIBED_DONORS"; sha256sum -c "$pkg/evidence/DonorObjects.sha256")
(cd "$ML/.lake/build/lib/lean"; sha256sum -c "$pkg/evidence/Stock.sha256")
[[ "$(git -C "$ML" rev-parse HEAD)" == 56a005855ea17e0b0958f73ec801ae140b0a1679 ]] || { echo 'Wrong Mathlib pin; refusing replay' >&2; exit 2; }
while read -r h p; do
    [[ "$(git hash-object "$BOOK/$p")" == "$h" ]] || { echo "Wrong donor source: $p" >&2; exit 2; }
done <"$pkg/evidence/DonorBlobs.txt"
copy="$(mktemp -d "${TMPDIR:-/tmp}/jaffe-prescribed-replay.XXXXXXXX")"
cp -a "$pkg"/. "$copy/"
echo "Replay working directory: $copy"
(cd "$copy"; bash check.sh --named)
echo "New replay logs are in $copy/build; original records were not modified."
