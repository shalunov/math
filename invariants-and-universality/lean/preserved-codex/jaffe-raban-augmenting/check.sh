#!/usr/bin/env bash
# Reproduce using the retained Lean toolchain and precompiled stock dependencies.
set -euo pipefail
cd "$(dirname "$0")"
source ./paths.sh
lean --version | grep -F 'version 4.35.0'
sha256sum --quiet -c evidence/Sources.sha256
(cd "$MATHLIB"
 echo '6fcb8417bf0d6056cebf3c9f9bacd4569f21f3b9c571c60649150b9118b55147  lake-manifest.json' | sha256sum --quiet -c -
)
(cd "$MATHLIB/.lake/build/lib/lean"; sha256sum --quiet -c -) <evidence/Stock.sha256
mkdir -p build/JR
while read -r d; do
  grep -F "$(git hash-object "donors/$d.lean") " evidence/Public.txt
  if [[ ! -f build/$d.olean ]]; then
    lean -j2 -R donors -o "build/$d.olean" "donors/$d.lean" >"build/$d.log" 2>&1
    cmp "build/$d.log" "evidence/$d.log"
  fi
done <donor-order.txt
sha256sum --quiet -c evidence/Donors.sha256
while read -r m; do
  if [[ ! -f build/JR/$m.olean ]]; then
    lean -j2 -DwarningAsError=true -o "build/JR/$m.olean" "JR/$m.lean"
  fi
done <modules.txt
sha256sum --quiet -c evidence/Objects.sha256
lean -j2 -DwarningAsError=true Client.lean >build/Client.txt
cmp build/Client.txt evidence/Client.txt
lean -j2 --run Kernel.lean >build/Kernel.txt
cmp build/Kernel.txt evidence/Kernel.txt
tail -n 2 build/Kernel.txt
