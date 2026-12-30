#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
export LEAN_PATH="$FJROOT/build:$RROOT/build"
sha256sum --quiet -c provider-sources.sha256
mkdir -p build/model-providers build/FirstJump/{Minima,Coding}/Internal
function compile_provider () {
  for part in "$@"; do
    printf '%s\n' "$part"
    lean -j2 -DwarningAsError=true -o "$FJROOT/build/$part.olean" "$part.lean"
  done
}
if [[ "${1:-all}" != coding ]]; then
  mkdir -p deps/FirstJump-Minima-Internal
  cp -a providers/FirstJump-Minima-Internal/. deps/FirstJump-Minima-Internal/
  (
    cd deps/FirstJump-Minima-Internal
    sha256sum --quiet -c SHA256SUMS
    (cd "$RROOT"; sha256sum --quiet -c "$DROOT/FirstJump-Minima-Internal/ProviderObjects.sha256")
    compile_provider FirstJump/Minima/Internal/{Basic,Null,Presentation,Split,Count,Pair,Sections,Random,Rank,Approximation,Jump,Chain} FirstJump/Minima/Internal
    lean -j2 -DwarningAsError=true -o "$FJROOT/build/MinimaInternalCheck.olean" MinimaInternalCheck.lean >"$FJROOT/build/model-providers/MinimaCheck.txt"
    cmp "$FJROOT/build/model-providers/MinimaCheck.txt" evidence/Axioms.txt
    (cd "$FJROOT"; sha256sum --quiet -c deps/FirstJump-Minima-Internal/evidence/Objects.sha256)
  )
fi
if [[ "${1:-all}" != minima ]]; then
  mkdir -p deps/FirstJump-Coding-Internal
  cp -a providers/FirstJump-Coding-Internal/. deps/FirstJump-Coding-Internal/
  (
    cd deps/FirstJump-Coding-Internal
    sha256sum --quiet -c internal/evidence/Sources.sha256
    compile_provider FirstJump/Coding/Internal/{Degree,Vertex,Words,History,State,Sums,Grid,Weak,Energy,Node,Choice,Drift,Conditional,Summable,Filtration} FirstJump/Coding/Internal
    lean -j2 -DwarningAsError=true internal/Receiver.lean >"$FJROOT/build/model-providers/CodingCheck.txt"
    cmp "$FJROOT/build/model-providers/CodingCheck.txt" internal/evidence/Receiver.txt
    (cd "$FJROOT"; sha256sum --quiet -c deps/FirstJump-Coding-Internal/internal/evidence/Objects.sha256)
  )
fi
