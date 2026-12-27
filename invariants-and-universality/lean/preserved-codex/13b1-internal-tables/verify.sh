#!/bin/bash
# Run once in a fresh extraction, with only stock Lean and Mathlib on LEAN_PATH.
set -euo pipefail
test -n "${LEAN_PATH:-}"
test ! -e check
mkdir -p check/logs
export LEAN_NUM_THREADS=2
export LEAN_SRC_PATH="$PWD/src:$PWD/prior/src:$PWD/prior/public:$PWD/prior/prior/src:$PWD/prior/prior/deps:${LEAN_SRC_PATH:-}"
opts=(-t0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
compile_modules () {
  local dir=$1 list=$2 m f
  while read -r m; do
    f="${m//./\/}"
    mkdir -p "$(dirname "check/$f.olean")"
    echo "lean ${opts[*]} -R $dir -o check/$f.olean $dir/$f.lean"
    lean "${opts[@]}" -R "$dir" -o "check/$f.olean" "$dir/$f.lean"
    echo "PASS $m"
  done < "$list"
}
(
  lean --version
  sha256sum -c sources.sha256
  (cd prior && sha256sum -c MANIFEST.sha256)
  if test -n "${VERIFIED_PROVIDERS:-}"; then
    export LEAN_PATH="$VERIFIED_PROVIDERS:$LEAN_PATH"
    echo "Reusing previously compiled provider objects, see prior/logs/strict.log and prior/logs/engine.log"
  else
    export LEAN_PATH="$PWD/check:$LEAN_PATH"
    compile_modules prior/prior/deps prior/prior/providers
    compile_modules prior/prior/src prior/prior/modules
    compile_modules prior/public prior/wadge-order
    compile_modules prior/src prior/modules
  fi
  export LEAN_PATH="$PWD/check:$LEAN_PATH"
  compile_modules src modules
) 2>&1 | tee check/logs/strict.log
export LEAN_PATH="$PWD/check:${VERIFIED_PROVIDERS:+$VERIFIED_PROVIDERS:}$LEAN_PATH"
(
  while read -r m; do
    echo "leanchecker -v $m"
    leanchecker -v "$m"
    echo "PASS $m"
  done < modules
) 2>&1 | tee check/logs/named.log
lean "${opts[@]}" Audit.lean 2>&1 | tee check/logs/axioms.log
python3 audit.py check/logs/axioms.log | tee check/logs/audit.log
lean "${opts[@]}" --run KernelCheck.lean 2>&1 | tee check/logs/kernel.log
