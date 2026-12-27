#!/usr/bin/env bash
# Give the pinned Mathlib checkout and a fresh output directory.
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
math="$(cd "$1" && pwd)"
mkdir "$2"
out="$(cd "$2" && pwd)"
cd "$root"
unset LEAN_PATH
export LEAN_NUM_THREADS=1
rev="$(git -C "$math" rev-parse HEAD)"
test "$rev" = 56a005855ea17e0b0958f73ec801ae140b0a1679
git -C "$math" diff --quiet HEAD -- Mathlib lake-manifest.json lean-toolchain
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
path="$(cd "$math" && lake env printenv LEAN_PATH)"
export LEAN_PATH="$out:$path"
flags=(--trust=0 -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false)
run_checked() {
  local status=0
  "$@" || status=$?
  printf 'exit %s\n' "$status"
  if ((status != 0)); then exit "$status"; fi
}
{
  lean --version
  echo "Mathlib $rev"
  echo "New sources"
  while read -r m; do
    dir=src
    sha256sum "$dir/$m.lean"
    echo "lean ${flags[*]} -R $dir -o OUT/$m.olean $dir/$m.lean"
    run_checked lean "${flags[@]}" -R "$dir" -o "$out/$m.olean" "$dir/$m.lean"
  done <audit/order
} 2>&1 | tee "$out/strict.log"
(
  cd "$out"
  echo "lean ${flags[*]} --run audit/Replay.lean audit/roots audit/order"
  run_checked lean "${flags[@]}" --run "$root/audit/Replay.lean" "$root/audit/roots" "$root/audit/order"
) 2>&1 | tee "$out/kernel.log"
(
  cd "$out"
  while read -r m; do
    echo "leanchecker -v $m"
    run_checked leanchecker -v "$m"
  done <"$root/audit/order"
) 2>&1 | tee "$out/leanchecker.log"
