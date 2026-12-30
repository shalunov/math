#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
export UPSTREAM="$FJROOT/build/compatible" PUBLIC="$RROOT/build"
export CODING_SRC="$DROOT/coding" SCALAR_SRC="$DROOT/FirstJump-Scalar" MAJORANTS_SRC="$DROOT/FirstJump-Majorants"
export REUSE_ORIGINAL="$FJROOT/build/original"
mkdir -p "$REUSE_ORIGINAL/FirstJump" "$UPSTREAM/FirstJump/Estimates"
cp -r build/FirstJump/{Coding,Coding.olean,Scalar,Scalar.olean} "$REUSE_ORIGINAL/FirstJump/"
if [[ ! -f "$REUSE_ORIGINAL/Gametheory/Brouwer.olean" ]]; then
  cp -r build/Gametheory "$REUSE_ORIGINAL/"
  cp -r build/FirstJump/Majorants build/FirstJump/Majorants.olean "$REUSE_ORIGINAL/FirstJump/"
fi
cd deps/FirstJump-Estimates
sha256sum --quiet -c SHA256SUMS
bash providers.sh
export LEAN_PATH="$UPSTREAM:$LEAN_PATH"
while read -r name; do
  echo "FirstJump/Estimates/$name"
  lean -j2 -DwarningAsError=true -o "$UPSTREAM/FirstJump/Estimates/$name.olean" "FirstJump/Estimates/$name.lean"
done < modules
lean -j2 -DwarningAsError=true -o "$UPSTREAM/FirstJump/Estimates.olean" FirstJump/Estimates.lean
(cd "$UPSTREAM"; sha256sum --quiet -c "$DROOT/FirstJump-Estimates/receipts/objects.sha256")
cp -r "$UPSTREAM/Gametheory" "$FJROOT/build/"
cp -r "$UPSTREAM/FirstJump/"{Majorants,Majorants.olean,Estimates,Estimates.olean} "$FJROOT/build/FirstJump/"
