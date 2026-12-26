#!/usr/bin/env bash
set -euo pipefail
base=$(cd "$(dirname "$0")" && pwd)
cd "$base/src"
m=$1
mkdir -p ../receipts/named
{
  set -x
  lean --version
  git hash-object "$m.lean"
  sha256sum "$m.lean"
  lean -j2 -t0 -DwarningAsError=true -DautoImplicit=false -o "$m.olean" "$m.lean"
  echo "strict compiler exit 0"
  sha256sum "$m.lean" "$m.olean"
} > "../receipts/named/$m.strict" 2>&1
{
  set -x
  sha256sum "$m.lean" "$m.olean"
  leanchecker -v "$m"
  echo "named kernel exit 0"
} > "../receipts/named/$m.kernel" 2>&1
