#!/usr/bin/env bash
set -euo pipefail
base=$(pwd)
export PATH=<producer-path>
export LEAN_PATH="$base/build:$base/../official"
export LEAN_NUM_THREADS=1
cd inputs/IU622
sha256sum -c --quiet SHA256SUMS
python3 - <<'PY' > cardinal-order.tsv
import json
for i in json.load(open('manifest.json'))['new_sources_in_order'][5:16]:
 print(i['file'][:-5],i['sha256'])
PY
while read -r m src; do
  echo "$src  $m.lean" | sha256sum -c -
  lean --trust=0 -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$base/build/$m.olean" "$m.lean"
  sha256sum "$base/build/$m.olean"
done < cardinal-order.tsv
