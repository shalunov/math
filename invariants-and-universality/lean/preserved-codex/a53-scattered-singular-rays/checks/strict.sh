#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
: "${IU_MATHLIB_LEAN_PATH:?pass the built Mathlib Lean search path}"
: "${IU_MATHLIB_ROOT:?pass the git checkout of Mathlib}"
test "$#" = 1
test "$(git -C "$IU_MATHLIB_ROOT" rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
mkdir "$1"
out=$(cd "$1" && pwd)
export LEAN_NUM_THREADS=1 LEAN_ABORT_ON_PANIC=1
export LEAN_PATH="$out:$IU_MATHLIB_LEAN_PATH"
sha256sum --check --quiet sources.sha256
lean --version
printf 'Mathlib %s\n' "$(git -C "$IU_MATHLIB_ROOT" rev-parse HEAD)"
opts=(--trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
echo lean "${opts[@]}"
n=0
while IFS= read -r f; do
  [[ "$f" == *.lean && "$f" != /* && "$f" != *..* ]]
  mkdir -p "$out/$(dirname "$f")"
  echo Checking "$f"
  (cd src && lean "${opts[@]}" -o "$out/${f%.lean}.olean" "$f")
  n=$((n+1))
done < build-order.txt
sha256sum --check --quiet sources.sha256
echo STRICT_OK "$n"
lean "${opts[@]}" checks/Contract.lean
echo CONTRACT_OK
leanchecker --verbose G53Main
echo LEANCHECKER_OK
