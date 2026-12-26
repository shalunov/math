#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_PATH="${1:?Absolute directory containing only the rebuilt public objects}"
out="${2:?Directory for receipts}"
[[ "$LEAN_PATH" = /* && -d "$LEAN_PATH" && -d "$out" ]]
flags=(-j2 -DautoImplicit=false -DwarningAsError=true)
(
  lean --version
  echo "FLAGS ${flags[*]}"
  sha256sum -c --quiet pins/sources.sha256
  echo "Verified sources before build"
  while read -r m; do
    [[ ! -e "$LEAN_PATH/$m.olean" ]]
    echo "STRICT $(sha256sum "src/$m.lean")"
    (cd src && lean "${flags[@]}" -o "$LEAN_PATH/$m.olean" "$m.lean")
    echo "OBJECT $(sha256sum "$LEAN_PATH/$m.olean" | cut -d' ' -f1) $m.olean"
  done < pins/modules.txt
  sha256sum -c --quiet pins/sources.sha256
  echo "PASS-strict"
) > "$out/strict.log" 2>&1
lean "${flags[@]}" checks/Names.lean > "$out/axioms.log" 2>&1
lean "${flags[@]}" --run checks/Replay311.lean pins/modules.txt pins/named.txt > "$out/kernel.log" 2>&1
python3 -B checks/receipts.py "$out"
