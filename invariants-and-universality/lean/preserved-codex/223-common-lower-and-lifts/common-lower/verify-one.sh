#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/src"
export LEAN_PATH="$PWD:$PWD/../lib"
m=$1
{ set -x
  lean --version
  git hash-object "$m.lean"
  sha256sum "$m.lean"
  lean -j3 -t0 -DwarningAsError=true -DautoImplicit=false -o "$m.olean" "$m.lean"
  echo 'strict compiler exit 0'
  sha256sum "$m.lean" "$m.olean"
  set +x
} >../receipts/$m.strict 2>&1
{ set -x
  sha256sum "$m.lean" "$m.olean"
  leanchecker -v "$m"
  echo 'named kernel exit 0'
  set +x
} >../receipts/$m.kernel 2>&1
echo "$m ok"
