#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
build=$(mktemp -d "$PWD/verified.XXXXXXXX")
mkdir -p receipts
ulimit -s 131072
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
cd src
while IFS= read -r m; do
  echo "Checking $m"
  (
    set -ex
    lean -s131072 -t0 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "$build/$m.olean" "$m.lean"
    sha256sum "$m.lean" "$build/$m.olean"
    echo 'lean exit=0'
  ) > "../receipts/$m.compile" 2>&1
  (
    set -ex
    leanchecker --verbose "$m"
    echo 'leanchecker exit=0'
  ) > "../receipts/$m.kernel" 2>&1
done < ../order
