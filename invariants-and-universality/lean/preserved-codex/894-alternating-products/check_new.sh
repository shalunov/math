#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
pkg="$PWD"
: "${WARMROOT:?existing checked warm root with build/ directory required; no bootstrap}"
: "${LEAN_PATH:?existing pinned Lean and Mathlib paths required; no bootstrap}"
test -d "$WARMROOT/build"
warm="$(cd "$WARMROOT" && pwd)"
[[ "$(lean --version)" == *"4.35.0"* && "$(lean --version)" == *"eb6cafb7290e8bd5f2937522d8d804f58f02bafc"* ]]
sha256sum --quiet -c RELEASE.sha256
(cd "$warm"; sha256sum --quiet -c "$pkg/external-warm.sha256")
(cd ordinary; sha256sum --quiet -c words/evidence/Source.sha256)
(cd internal; sha256sum --quiet -c wm/evidence/Source.sha256)
(cd links; sha256sum --quiet -c SHA256SUMS)
basepath="$warm/build:$LEAN_PATH"
out="$(mktemp -d)"
# These original scripts build newly supplied modules only, into distinct output roots.
LEAN_PATH="$basepath" WORDS_OUT="$out/ordinary" bash ordinary/words/check.sh
LEAN_PATH="$basepath" COHEN_MODEL_OUT="$out/internal" bash internal/wm/check.sh
LEAN_PATH="$out/ordinary:$basepath" lean -j2 -DwarningAsError=true links/Ordinary.lean > "$out/Ordinary.txt"
cmp "$out/Ordinary.txt" links/Ordinary.txt
LEAN_PATH="$out/internal:$basepath" lean -j2 -DwarningAsError=true links/Link.lean > "$out/Link.txt"
cmp "$out/Link.txt" links/Link.txt
printf 'New sources and both linked clients checked; output: %s\n' "$out"
