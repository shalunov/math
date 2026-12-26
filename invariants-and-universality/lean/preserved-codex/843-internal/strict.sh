#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${BUILD:?absolute path to build root containing dep/}"
: "${EXTRA:?use LEAN_PATH from pinned mathlib}"
export LEAN_PATH="$BUILD/out:$BUILD/dep:$EXTRA"
mkdir -p "$BUILD/out"
strict=(lean --trust=0 -j2 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false)
lean --version
while read -r name; do
  file="$name.lean"
  sha256sum "$file"
  echo "${strict[*]} -o \$BUILD/out/$name.olean $file"
  "${strict[@]}" -o "$BUILD/out/$name.olean" "$file"
  echo "exit=0 $name"
  (cd "$BUILD/out"; sha256sum "$name.olean")
done < "${1:-modules.txt}"
