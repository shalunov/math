#!/bin/bash
# Verify this delta only. Use the existing, strictly verified providers.
set -euo pipefail
: "${BASE:?Absolute path of the original internal-tables release}"
: "${VERIFIED_PROVIDERS:?Absolute colon-separated paths to the 130 verified provider objects}"
: "${LEAN_PATH:?Stock Lean and Mathlib path}"
: "${TREE:?Absolute path of the original finite-search release}"
test ! -e check
mkdir -p check/logs
export LEAN_NUM_THREADS=2
export LEAN_SRC_PATH="$PWD/src:$TREE/src:$BASE/src:$BASE/prior/src:$BASE/prior/public:$BASE/prior/prior/src:$BASE/prior/prior/deps:${LEAN_SRC_PATH:-}"
export LEAN_PATH="$PWD/check:$VERIFIED_PROVIDERS:$LEAN_PATH"
opts=(-t0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
(
  lean --version
  sha256sum -c sources.sha256
  (cd "$BASE" && sha256sum -c --quiet MANIFEST.sha256)
  (cd "$TREE" && sha256sum -c --quiet MANIFEST.sha256)
  echo 'PASS both existing provider manifests'
  while read -r m; do
    echo "lean ${opts[*]} -R src -o check/$m.olean src/$m.lean"
    lean "${opts[@]}" -R src -o "check/$m.olean" "src/$m.lean"
    echo "PASS $m"
  done < modules
) 2>&1 | tee check/logs/strict.log
(
  while read -r m; do
    echo "leanchecker -v $m"
    leanchecker -v "$m"
    echo "PASS $m"
  done < modules
) 2>&1 | tee check/logs/named.log &
named=$!
lean "${opts[@]}" --run KernelCheck.lean 2>&1 | tee check/logs/kernel.log &
kernel=$!
lean "${opts[@]}" Audit.lean 2>&1 | tee check/logs/axioms.log
python3 audit.py check/logs/axioms.log | tee check/logs/audit.log
wait "$named"
wait "$kernel"
