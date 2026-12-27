#!/usr/bin/env bash
set -eu
export PATH="$PWD/../stock/bin:$PATH"
export LEAN_PATH="$PWD/build:$PWD/../ordered/build:$PWD/../build"
m="$1"
log="receipts/$m.strict"
{
  lean --version
  sha256sum "src/$m.lean"
  echo "lean --trust=0 -DwarningAsError=true -j2 -R src -o build/$m.olean src/$m.lean"
  lean --trust=0 -DwarningAsError=true -j2 -R src -o "build/$m.olean" "src/$m.lean" || { tail -100 "$log" >&3; exit 1; }
  sha256sum "build/$m.olean"
  echo "exit=0"
} 3>&1 > "$log" 2>&1
{
 echo "leanchecker -v $m"
 leanchecker -v "$m"
 echo "exit=0"
} > "receipts/$m.kernel" 2>&1
cat "receipts/$m.kernel"
