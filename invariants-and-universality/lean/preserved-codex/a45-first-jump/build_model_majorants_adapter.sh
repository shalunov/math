#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
export LEAN_PATH="$FJROOT/build:$RROOT/build"
sha256sum --quiet -c provider-sources.sha256
mkdir -p deps/FirstJump-Majorants-Receiver
cp -a providers/FirstJump-Majorants-Receiver/. deps/FirstJump-Majorants-Receiver/
mkdir -p build/FirstJump/Majorants build/model-providers
cd deps/FirstJump-Majorants-Receiver
sha256sum --quiet -c SHA256SUMS
(cd "$RROOT/build";sha256sum --quiet -c "$DROOT/FirstJump-Majorants-Receiver/evidence/PublicObjects.sha256")
(cd "$FJROOT"; sha256sum --quiet -c "$DROOT/FirstJump-Majorants-Receiver/evidence/LeadSources.sha256")
(cd "$FJROOT/build"; sha256sum --quiet -c "$DROOT"/FirstJump-Majorants-Receiver/evidence/{LeadObjects,MajorantObjects,ShiftedObjects}.sha256)
for m in ReceiverGrid EstimateAdapter ShiftedAdapter;do
  name=FirstJump/Majorants/$m
  echo "$name"
  lean -j2 -DwarningAsError=true -o "$FJROOT/build/$name.olean" "$name.lean"
done
(cd "$FJROOT/build"; sha256sum --quiet -c "$DROOT/FirstJump-Majorants-Receiver/evidence/Objects.sha256")
lean -DwarningAsError=true Receiver.lean >"$FJROOT/build/model-providers/AdapterCheck.txt"
cmp "$FJROOT/build/model-providers/AdapterCheck.txt" evidence/Receiver.txt
