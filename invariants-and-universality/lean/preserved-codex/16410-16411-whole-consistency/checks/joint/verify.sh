#!/usr/bin/env bash
set -euo pipefail
# Start with the Mathlib environment matching inputs/Toolchain.
# Use a clean output directory. Prebuilt dependencies may be placed on
# LEAN_PATH by the caller and selected with the --delta argument.
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
python3 check_package.py
out="$(mktemp -d)"
echo "Object directory is $out"
export LEAN_PATH="$out:${LEAN_PATH:?Use the pinned Mathlib environment}"
flags=(--trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
while IFS=$'\t' read -r m stage source rest; do
  if [[ "$m" == module ]]; then continue; fi
  if [[ "${1:-}" == --delta && "$stage" != src ]]; then continue; fi
  target="$out/${m//.//}.olean"
  mkdir -p "$(dirname "$target")"
  echo "$source"
  (cd "$stage" && lean "${flags[@]}" -o "$target" "${source#*/}")
done <source-order.tsv
while read -r m; do
  leanchecker -v "$m"
  leanchecker-paranoid -v "$m"
done <new.txt
lean "${flags[@]}" --run checks/joint/Kernel.lean
lean "${flags[@]}" --run checks/joint/Dependencies.lean
for f in checks/*/Audit.lean; do lean "${flags[@]}" "$f"; done
