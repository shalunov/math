#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
build=$(mktemp -d "$PWD/checked.XXXXXXXX")
ulimit -s 131072
mkdir -p receipts
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
cd src
while IFS= read -r m; do
    printf 'Checking %s\n' "$m"
    args=(-t0 -DwarningAsError=true)
    args+=(-DautoImplicit=false -DrelaxedAutoImplicit=false)
    if [[ "$m" = IU1077LinkCounts ]]; then args+=(-s131072); fi
    (
      set -ex
      lean "${args[@]}" -o "$build/$m.olean" "$m.lean"
      sha256sum "$m.lean" "$build/$m.olean"
      echo "lean exit=0"
    ) > "../receipts/$m.compile" 2>&1
    (
      set -ex
      leanchecker --verbose "$m"
      echo "leanchecker exit=0"
    ) > "../receipts/$m.kernel" 2>&1
done < ../order
