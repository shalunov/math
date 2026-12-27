#!/bin/bash
set -euo pipefail
: "${LEAN_PATH:?}" "${LEAN_SRC_PATH:?}"
mkdir -p check logs
opts=(-t0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
build() {
 lean --version
 while read -r m; do
   echo "lean ${opts[*]} -R src -o check/$m.olean src/$m.lean"
   lean "${opts[@]}" -R src -o "check/$m.olean" "src/$m.lean"
   sha256sum "src/$m.lean" "check/$m.olean"
   echo "PASS $m"
 done <"${1:-modules}"
}
build "${1:-modules}" 2>&1 | tee "logs/strict-$2.log" &
pid=$!
(
 while read -r m; do
   while ! grep -q "^PASS $m$" "logs/strict-$2.log" 2>/dev/null; do
     kill -0 "$pid" 2>/dev/null || exit 2
     sleep 1
   done
   echo "leanchecker -v $m"
   leanchecker -v "$m"
   echo "PASS $m"
 done <"${1:-modules}"
) 2>&1 | tee "logs/named-$2.log" &
pid2=$!
wait "$pid"
wait "$pid2"
