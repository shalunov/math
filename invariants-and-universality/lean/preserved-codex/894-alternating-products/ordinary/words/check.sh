#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum --quiet -c words/evidence/Source.sha256
out="${WORDS_OUT:-$(mktemp -d)}"
mkdir -p "$out/CohenWords"
export LEAN_PATH="$out:$LEAN_PATH"
modules=(Cuts Rule Decode Cylinder Complexity Program Overspend Piece Weak Sections Price Search Commit Test Deadline Cap Forward Tables Category Fiber Targets Pair Bins Atoms Bernoulli Mixture Threshold Limit Without Rows CatSuffix Thick Average Backward CatSearch First Selected MixSuffix MixSearch Baire Density Local Output Failure Full Ordinary Terminal)
for f in "${modules[@]}"; do
  lean -j2 -DwarningAsError=true -o "$out/CohenWords/$f.olean" "CohenWords/$f.lean"
done
lean -j2 -DwarningAsError=true -o "$out/CohenWords.olean" CohenWords.lean
lean -j2 -DwarningAsError=true words/Client.lean >"$out/Client.txt"
cmp "$out/Client.txt" words/evidence/Client.txt
LEAN_NUM_THREADS=1 leanchecker -v "${modules[@]/#/CohenWords.}" CohenWords
