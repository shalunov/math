#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD"
flags=(-j1 --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false)
lean --version
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
sha256sum --check source.sha256
while IFS= read -r name; do
  echo "lean ${flags[*]} -o $name.olean $name.lean"
  lean "${flags[@]}" -o "$name.olean" "$name.lean"
  echo "compiler exit 0 $name"
  echo "leanchecker -v $name"
  leanchecker -v "$name"
  echo "kernel exit 0 $name"
done < modules.txt
echo 'leanchecker --fresh -v IU4103Audit'
leanchecker --fresh -v IU4103Audit
echo 'fresh exit 0 IU4103Audit'
