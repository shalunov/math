#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/env.sh"
cd "$ROOT"
mkdir -p build/FirstJump/Majorants build/receipt
lean --version | tee build/receipt/Lean.txt
grep -Fq eb6cafb7290e8bd5f2937522d8d804f58f02bafc build/receipt/Lean.txt
sha256sum --quiet -c sources.sha256
test "$(sha256sum "$DEPS/mathlib/lake-manifest.json" | cut -d' ' -f1)" = "$(cat mathlib-manifest.sha256)"
bash brouwer.sh
for m in Cube Approximation Ball Trim Constraints Family Events Prefixes; do
  echo "Compiling FirstJump.Majorants.$m"
  lean -DwarningAsError=true -o "build/FirstJump/Majorants/$m.olean" "FirstJump/Majorants/$m.lean"
done
echo "Compiling FirstJump.Majorants"
lean -DwarningAsError=true -o build/FirstJump/Majorants.olean FirstJump/Majorants.lean
sha256sum build/Gametheory/*.olean build/FirstJump/Majorants.olean build/FirstJump/Majorants/*.olean > build/receipt/Objects.sha256
