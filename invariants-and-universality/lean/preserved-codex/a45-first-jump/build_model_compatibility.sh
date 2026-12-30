#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
export LEAN_PATH="$FJROOT/build:$RROOT/build"
sha256sum --quiet -c provider-sources.sha256
mkdir -p deps/FirstJump-Transfer-Compatibility
cp -a providers/FirstJump-Transfer-Compatibility/. deps/FirstJump-Transfer-Compatibility/
mkdir -p build/FirstJump/Transfer build/model-providers
cd deps/FirstJump-Transfer-Compatibility
sha256sum --quiet -c SHA256SUMS
(cd "$RROOT"; sha256sum --quiet -c "$DROOT/FirstJump-Transfer-Compatibility/receipts/PublicObjects.sha256")
(cd "$FJROOT"; sha256sum --quiet -c "$DROOT/FirstJump-Transfer-Compatibility/receipts/LeadSources.sha256")
(cd "$FJROOT/build"; sha256sum --quiet -c "$DROOT"/FirstJump-Transfer-Compatibility/receipts/{Minima,Transfer,PinnedLeadObjects}.sha256)
for n in NameCuts Presentations Normalized Programs Compatibility; do
  f=FirstJump/Transfer/$n
  echo "$f"
  lean -j2 -DwarningAsError=true -o "$FJROOT/build/$f.olean" "$f.lean"
done
lean -j2 -DwarningAsError=true -o "$FJROOT/build/CompatibilityClient.olean" CompatibilityClient.lean >"$FJROOT/build/model-providers/CompatibilityCheck.txt"
cmp "$FJROOT/build/model-providers/CompatibilityCheck.txt" receipts/Client.txt
(cd "$FJROOT/build"; sha256sum --quiet -c "$DROOT/FirstJump-Transfer-Compatibility/receipts/Objects.sha256")
