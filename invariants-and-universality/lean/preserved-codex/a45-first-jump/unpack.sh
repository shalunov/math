#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --quiet -c provider-sources.sha256
mkdir -p deps/coding
cp -a providers/FirstJump-Coding/. deps/coding/
for d in FirstJump-Majorants FirstJump-Minima FirstJump-Transfer FirstJump-Shifted FirstJump-Scalar FirstJump-Estimates; do
  mkdir -p "deps/$d"
  cp -a "providers/$d/." "deps/$d/"
done
for d in coding FirstJump-Majorants FirstJump-Scalar FirstJump-Minima FirstJump-Transfer FirstJump-Estimates FirstJump-Shifted; do (cd "deps/$d" && sha256sum --quiet -c SHA256SUMS); done
