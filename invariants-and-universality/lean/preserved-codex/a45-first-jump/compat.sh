#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
mkdir -p build/compat/Gametheory build/compat/FirstJump/Majorants build/vendor/Gametheory
export LEAN_PATH="$FJROOT/build/compat:$LEAN_PATH"
cp -r build/FirstJump/Coding build/FirstJump/Coding.olean build/compat/FirstJump/
lean -DwarningAsError=true -o build/compat/FirstJump/BrouwerImports.olean FirstJump/BrouwerImports.lean
for name in Simplex Scarf PathComponents ScarfPath Brouwer Brouwer_product; do
  echo "Gametheory/$name"
  src="deps/FirstJump-Majorants/vendor/Brouwer/Gametheory/$name.lean"
  sed 's/^import Mathlib$/import FirstJump.BrouwerImports/' "$src" > "build/vendor/Gametheory/$name.lean"
  (cd build/vendor; lean -o "$FJROOT/build/compat/Gametheory/$name.olean" "Gametheory/$name.lean")
done
cd deps/FirstJump-Majorants
for name in /Cube /Approximation /Ball /Trim /Constraints /Family /Events /Prefixes '' /Coding; do
  path=FirstJump/Majorants"$name"
  echo "$path"
  lean -DwarningAsError=true -o "$FJROOT/build/compat/$path.olean" "$path.lean"
done
cd "$FJROOT"
mkdir -p build/original/FirstJump
cp -r build/Gametheory build/original/
cp -r build/FirstJump/Majorants build/FirstJump/Majorants.olean build/original/FirstJump/
cp -r build/compat/Gametheory build/
cp -r build/compat/FirstJump/Majorants build/compat/FirstJump/Majorants.olean build/compat/FirstJump/BrouwerImports.olean build/FirstJump/
