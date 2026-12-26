#!/usr/bin/env bash
set -euo pipefail
base=$(pwd)
export PATH=<producer-path>
export LEAN_PATH="$base/build:$base/../official"
export LEAN_NUM_THREADS=1
cd inputs/IU622
sha256sum -c --quiet SHA256SUMS
echo '6e9db2b0726637e00d7593467db9db66e94f9b11cacee2d8c6f9da7ee0d6ee22  manifest.json'|sha256sum -c -
python3 - <<'PY' > fusion-order.tsv
import json
m=json.load(open('manifest.json'))
for i in m['readonly_imports_in_order'][1:] + m['new_sources_in_order'][:5]:
 print(i['file'][:-5],i['sha256'],i.get('olean_sha256','new'))
PY
while read -r m src obj; do
  echo "$src  $m.lean" | sha256sum -c -
  if [[ ! -e "$base/build/$m.olean" ]]; then
    lean --trust=0 -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$base/build/$m.olean" "$m.lean"
  fi
  if [[ "$obj" == new ]]; then
    sha256sum "$base/build/$m.olean"
  else
    echo "$obj  $base/build/$m.olean" | sha256sum -c -
  fi
done < fusion-order.tsv
