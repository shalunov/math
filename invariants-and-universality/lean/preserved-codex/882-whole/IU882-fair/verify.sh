#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_PATH:?Set LEAN_PATH to the provider object roots including Mathlib and packages}"
export LEAN_PATH="$PWD/build:$LEAN_PATH"
mkdir -p build receipts
[[ "$(lean --githash)" == eb6cafb7290e8bd5f2937522d8d804f58f02bafc ]]
lean --version > receipts/toolchain.txt
lean --githash >> receipts/toolchain.txt
sha256sum "$(command -v lean)" "$(command -v leanchecker)" >> receipts/toolchain.txt
sha256sum -c SOURCES.sha256 >receipts/input.log
if [[ -n "${CHECK_WARM_INPUTS:-}" ]]; then
 sha256sum -c receipts/provider-sources.sha256 receipts/provider-objects.sha256 >receipts/provider-in.log
fi
while read -r m; do
 src="src/$m.lean"
 dst="build/$m.olean"
 printf 'checking %s\n' "$m"
 {
  sha256sum "$src"
  echo "lean -j2 -t0 -DwarningAsError=true -R src -o $dst $src"
  lean -j2 -t0 -DwarningAsError=true -R src -o "$dst" "$src"
  echo strict_exit=0
  sha256sum "$src" "$dst"
 } >"receipts/$m.strict.log" 2>&1
 {
  sha256sum "$src" "$dst"
  echo "leanchecker -v $m"
  leanchecker -v "$m"
  echo kernel_exit=0
  sha256sum "$src" "$dst"
 } >"receipts/$m.kernel.log" 2>&1
done < modules.txt
for a in Heads Axioms; do
 {
  sha256sum audit/$a.lean src/*.lean build/IU882Coin*.olean build/IU882CommonStrict.olean
  echo "lean -j2 -t0 -DwarningAsError=true audit/$a.lean"
  lean -j2 -t0 -DwarningAsError=true audit/$a.lean
  echo audit_exit=0
 } >receipts/$a.log 2>&1
done
sha256sum -c SOURCES.sha256 >receipts/output.log
cmp receipts/input.log receipts/output.log
if [[ -n "${CHECK_WARM_INPUTS:-}" ]]; then
 sha256sum -c receipts/provider-sources.sha256 receipts/provider-objects.sha256 >receipts/provider-out.log
 cmp receipts/provider-in.log receipts/provider-out.log
fi
