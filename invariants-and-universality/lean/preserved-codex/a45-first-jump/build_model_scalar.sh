#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
export LEAN_PATH="$FJROOT/build:$RROOT/build"
sha256sum --quiet -c provider-sources.sha256
mkdir -p build/model-providers build/FirstJump/Scalar/Internal
mkdir -p deps/FirstJump-Scalar-Internal
cp -a providers/FirstJump-Scalar-Internal/. deps/FirstJump-Scalar-Internal/
cd deps/FirstJump-Scalar-Internal
sha256sum --quiet -c SHA256SUMS
sha256sum --quiet -c evidence/Source.sha256
(cd "$RROOT"
 sha256sum --quiet -c "$DROOT/FirstJump-Scalar-Internal/evidence/PublicSources.sha256"
 sha256sum --quiet -c "$DROOT/FirstJump-Scalar-Internal/evidence/PublicObjects.sha256")
for m in /Grid /Graph /Order /Mass /Effective /Minimum /Fair /Raster /Law /Open /Density /Null /Choice /Export /Symmetry /Precision '';do
  path=FirstJump/Scalar/Internal"$m"
  echo "$path"
  lean -j2 -DwarningAsError=true -o "$FJROOT/build/$path.olean" "$path.lean"
done
lean -j2 -DwarningAsError=true -o "$FJROOT/build/FirstJump/Scalar/Internal/Receipt.olean" FirstJump/Scalar/Internal/Receipt.lean >"$FJROOT/build/model-providers/ScalarCheck.txt"
cmp "$FJROOT/build/model-providers/ScalarCheck.txt" evidence/Client.txt
(cd "$FJROOT/build"; sha256sum --quiet -c "$DROOT/FirstJump-Scalar-Internal/evidence/Objects.sha256")
