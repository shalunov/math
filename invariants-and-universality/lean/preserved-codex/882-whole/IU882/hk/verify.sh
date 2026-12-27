#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD/build:$PWD/../build"
mkdir -p build receipts
[[ "$(lean --githash)" == eb6cafb7290e8bd5f2937522d8d804f58f02bafc ]]
lean --version > receipts/toolchain.txt
lean --githash >> receipts/toolchain.txt
sha256sum "$(command -v lean)" "$(command -v leanchecker)" >> receipts/toolchain.txt
sha256sum -c receipts/prior-objects.sha256 > receipts/prior-input.log
sha256sum -c SOURCES.sha256 > receipts/input-hashes.txt
while read -r m; do
  src="src/$m.lean"
  dst="build/$m.olean"
  printf 'checking %s\n' "$m"
  {
    sha256sum "$src"
    echo "lean -t0 -j3 -DwarningAsError=true -R src -o $dst $src"
    lean -t0 -j3 -DwarningAsError=true -R src -o "$dst" "$src"
    echo "strict_exit=0"
    sha256sum "$src" "$dst"
  } >"receipts/$m.strict.log" 2>&1
  {
    sha256sum "$src" "$dst"
    echo "leanchecker -v $m"
    leanchecker -v "$m"
    echo "kernel_exit=0"
    sha256sum "$src" "$dst"
  } >"receipts/$m.kernel.log" 2>&1
done < modules.txt
sha256sum -c SOURCES.sha256 > receipts/output-hashes.txt
sha256sum -c receipts/prior-objects.sha256 > receipts/prior-output.log
cmp receipts/prior-input.log receipts/prior-output.log
