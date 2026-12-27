#!/bin/bash
set -euo pipefail
: "${VERIFIED_PROVIDERS:?}" "${BASE:?}" "${TREE:?}" "${OUTER:?}" "${PUBLIC:?}" "${LEAN_PATH:?}" "${LEAN_SRC_PATH:?}"
mkdir -p check/logs
python3 prep.py | tee check/logs/identity.log
export LEAN_NUM_THREADS=2
export LEAN_PATH="$PWD/check:$VERIFIED_PROVIDERS:$LEAN_PATH"
export LEAN_SRC_PATH="$PWD/src:$PUBLIC:$OUTER/src:$TREE/src:$BASE/src:$BASE/prior/src:$BASE/prior/public:$BASE/prior/prior/src:$BASE/prior/prior/deps:$LEAN_SRC_PATH"
opts=(-t0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
(
 lean --version
 sha256sum -c sources.sha256
 while read -r m; do
   echo "lean ${opts[*]} -R src -o check/$m.olean src/$m.lean"
   lean "${opts[@]}" -R src -o "check/$m.olean" "src/$m.lean"
   sha256sum "src/$m.lean" "check/$m.olean"
   echo "PASS $m"
 done <modules
) 2>&1 | tee check/logs/strict.log &
b=$!
(
 while read -r m; do
   while ! grep -q "^PASS $m$" check/logs/strict.log 2>/dev/null; do
     kill -0 "$b" 2>/dev/null || exit 2
     sleep 1
   done
   echo "leanchecker -v $m"
   leanchecker -v "$m"
   echo "PASS $m"
 done <modules
) 2>&1 | tee check/logs/named.log &
n=$!
wait "$b"
lean "${opts[@]}" --run KernelCheck.lean 2>&1 | tee check/logs/kernel.log &
k=$!
lean "${opts[@]}" Audit.lean 2>&1 | tee check/logs/axioms.log
python3 audit.py check/logs/axioms.log | tee check/logs/audit.log
wait "$k"
wait "$n"
