#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_PATH="${1:?Supply an absolute, empty olean directory}"
[[ "$LEAN_PATH" = /* && -d "$LEAN_PATH" && -z "$(ls -A "$LEAN_PATH")" ]]
lean --version
(
 cd vendor
 while read -r m; do
   echo "PUBLIC $m"
   lean -j2 -DwarningAsError=true -o "$LEAN_PATH/$m.olean" "$m.lean"
 done < ../pins/public.txt
)
lean -j2 -DautoImplicit=false -DwarningAsError=true checks/Ingress.lean
echo PASS-public
