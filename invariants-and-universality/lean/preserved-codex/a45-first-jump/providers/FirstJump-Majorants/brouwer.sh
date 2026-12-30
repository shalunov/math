#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/env.sh"
cd "$BROOT"
mkdir -p "$ROOT/build/Gametheory"
for t in Simplex Scarf PathComponents ScarfPath Brouwer Brouwer_product; do
  echo "Compiling Gametheory.$t"
  lean -o "$ROOT/build/Gametheory/$t.olean" "Gametheory/$t.lean"
done
