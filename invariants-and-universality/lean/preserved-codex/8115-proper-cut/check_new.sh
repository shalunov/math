#!/usr/bin/env bash
# Warm incremental verification only; never build or download earlier providers.
set -euo pipefail
cd "$(dirname "$0")"
PKGROOT="$(pwd)"
: "${FJROOT:?Set FJROOT to the checked A.4.5 workspace}"
: "${PREDROOT:?Set PREDROOT to the checked 8.9.3 workspace}"
FJROOT="$(cd "$FJROOT" && pwd)"
PREDROOT="$(cd "$PREDROOT" && pwd)"
source "$FJROOT/env.sh"
RRROOT="$FJROOT/upstream/build"
FJBUILD="$FJROOT/build"
MATHLIBROOT="$DROOT/mathlib"
LEAN="$DROOT/lean/bin/lean"
"$LEAN" --version | grep -F eb6cafb7290e8bd5f2937522d8d804f58f02bafc
if test -e "$MATHLIBROOT/.git"; then
  test "$(git -C "$MATHLIBROOT" rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
fi
sha256sum --quiet -c RELEASE.sha256
while IFS=$'\t' read -r root digest path; do
  case "$root" in
    FJBUILD) directory="$FJBUILD" ;;
    RRROOT) directory="$RRROOT" ;;
    PREDROOT) directory="$PREDROOT" ;;
    MATHLIBROOT) directory="$MATHLIBROOT" ;;
    *) echo "Unknown fingerprint root: $root" >&2; exit 1 ;;
  esac
  printf '%s  %s\n' "$digest" "$directory/$path" | sha256sum --quiet -c -
done < external-warm.tsv
export LEAN_PATH="$PKGROOT/build:$PREDROOT/build:$LEAN_PATH"
while IFS= read -r src; do
  dst="build/${src%.lean}.olean"
  mkdir -p "$(dirname "$dst")"
  if [[ ! -e "$dst" ]]; then
    "$LEAN" -j3 -DwarningAsError=true -o "$dst" "$src"
  fi
  grep -F "  $dst" original-objects.sha256 | sha256sum --quiet -c -
done < SOURCE-ORDER.txt
sha256sum --quiet -c original-objects.sha256
mkdir -p build/client-logs
while IFS=$'\t' read -r client receipt; do
  name="${client//\//_}"
  "$LEAN" -j3 -DwarningAsError=true "$client" >"build/client-logs/$name.txt"
  cmp "$receipt" "build/client-logs/$name.txt"
done < CLIENTS.tsv
echo "Checked 49 new modules and six original clients; prior closure unchanged."
