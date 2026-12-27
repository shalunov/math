#!/usr/bin/env bash
set -euo pipefail
bo=$(realpath "${1:?existing IU611 object directory with CohenModel}")
out=$(realpath -m "${2:?new object directory}")
mkdir "$out"
cd "$(dirname "$0")"
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
export LEAN_PATH="$out:$bo" LEAN_NUM_THREADS=1
while IFS=$'\t' read -r module source sha object imports; do
  if [[ "$module" == module ]]; then continue; fi
  if [[ "$module" == CohenModel ]]; then
    echo "$object  $bo/$module.olean" | sha256sum --check -
    continue
  fi
  echo "$sha  public/$module.lean" | sha256sum --check -
  (cd public && lean --trust=0 -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$out/$module.olean" "$module.lean")
  echo "$object  $out/$module.olean" | sha256sum --check -
done < Public.tsv
