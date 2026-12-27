#!/bin/bash
# Run with Lean 4.35.0 and stock Mathlib in the environment, from this folder.
set -euo pipefail
test -n "${LEAN_PATH:-}"
python3 provision.py
test ! -e check
mkdir -p check/logs
export LEAN_PATH="$PWD/check:$LEAN_PATH"
export LEAN_SRC_PATH="$PWD/src:$PWD/deps:${LEAN_SRC_PATH:-}"
export LEAN_NUM_THREADS=2
opts=(-t0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
compile_modules () {
  local dir=$1 list=$2 m
  while read -r m; do
    echo "lean ${opts[*]} -R $dir -o check/$m.olean $dir/$m.lean"
    lean "${opts[@]}" -R "$dir" -o "check/$m.olean" "$dir/$m.lean"
    echo "PASS $m"
  done < "$list"
}
(
  lean --version
  sha256sum -c sources.sha256
  compile_modules deps providers
  compile_modules src modules
) 2>&1 | tee check/logs/strict.log
(
  while read -r m; do
    echo "leanchecker -v $m"
    leanchecker -v "$m"
    echo "PASS $m"
  done < modules
) 2>&1 | tee check/logs/named.log
lean "${opts[@]}" Audit.lean 2>&1 | tee check/logs/axioms.log
python3 audit.py check/logs/axioms.log
lean "${opts[@]}" --run KernelCheck.lean 2>&1 | tee check/logs/kernel.log
