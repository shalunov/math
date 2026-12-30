#!/usr/bin/env bash
# Optional mixed import check against the already-compiled private tape client.
set -euo pipefail
cd "$(dirname "$0")"
ROOT=$PWD
RR=${1:-../rr}
EXTERNAL=${2:-../minima}
INTERNAL=${3:-$ROOT}
source "$RR/env.sh"
echo '2bbda0dfba6c7da96d33cc940c5e04fd14e35430429e703397568600d234f892  SHA256SUMS' | (cd "$EXTERNAL"; sha256sum --quiet -c -)
(cd "$EXTERNAL"; sha256sum --quiet -c SHA256SUMS; sha256sum --quiet -c evidence/Objects.sha256)
(cd "$INTERNAL"; sha256sum --quiet -c evidence/Objects.sha256)
mkdir -p build/interop/FirstJump/Minima
cp -R "$EXTERNAL/build/FirstJump" build/interop/
cp -R "$INTERNAL/build/FirstJump/Minima/Internal" "$INTERNAL/build/FirstJump/Minima/Internal.olean" build/interop/FirstJump/Minima/
LEAN_PATH="$PWD/build/interop:$LEAN_PATH" lean -j2 -DwarningAsError=true MinimaInterop.lean >evidence/Interop.txt
cat evidence/Interop.txt
