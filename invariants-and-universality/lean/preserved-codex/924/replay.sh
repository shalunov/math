#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root="$PWD"
sha256sum -c SHA256SUMS
repo="$(cd "${IU_MATH:?Set IU_MATH to the shalunov/math checkout}" && pwd)"
project="$(cd "${IU_PROJECT:-$root}" && pwd)"
unset LEAN_PATH LEAN_SRC_PATH
for f in lake-manifest.json lakefile.toml lean-toolchain; do cmp "$root/$f" "$project/$f"; done
if [[ ! -d "$project/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib" ]]; then
  (cd "$project" && lake exe cache get)
fi
stock="$(cd "$project" && lake env printenv LEAN_PATH)"
out="$(mktemp -d "$root/.check.XXXXXXXX")"
echo "Output $out"
mkdir "$out/obj"
python3 verify.py "$repo" "$project" --stage "$out/src"
export LEAN_PATH="$out/obj:$stock"
export LEAN_NUM_THREADS=1
flags=(--trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -Ddebug.skipKernelTC=false)
cd "$out/src"
while read -r m; do
  echo "Compiling $m"
  lean "${flags[@]}" -o "$out/obj/$m.olean" "$m.lean"
done < <(tail -n+2 "$root/order.tsv" | cut -f1)
cd "$root"
python3 verify.py "$repo" "$project" --objects "$out/obj"
lean "${flags[@]}" Loaded.lean >"$out/loaded"
cmp "$out/loaded" receipts/Loaded.log
lean "${flags[@]}" Printed.lean
lean "${flags[@]}" Audit.lean
leanchecker -v IU924
leanchecker --fresh -v IU924
echo 'PASS IU924'
