#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD/obj:$PWD/../IU4103Proof"
flags=(-j1 --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false)
lean --version
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
python3 check-pins.py
while IFS= read -r m; do
  echo "lean ${flags[*]} -R imports -o obj/$m.olean imports/$m.lean"
  lean "${flags[@]}" -R imports -o "obj/$m.olean" "imports/$m.lean"
  echo "$m exit 0"
done < dependencies.txt
