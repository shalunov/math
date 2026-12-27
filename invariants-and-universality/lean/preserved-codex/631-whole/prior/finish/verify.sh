#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p receipts
export LEAN_NUM_THREADS=1
export LEAN_PATH="$PWD:$PWD/deps:$PWD/../roster/join:$PWD/../roster:$PWD/../src:$LEAN_PATH"
flags=(--trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
check631() { lean "${flags[@]}" -o "$1.olean" "$1.lean"; }
if [ "${1:-}" = providers ]; then
  source imports.sh >receipts/providers.log 2>&1
  check631 deps/Crosswalk >receipts/crosswalk.log 2>&1
fi
exec >receipts/strict.log 2>&1
set -x
lean --version
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
test "$(head -1 ../packages.tsv | cut -f3)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
test "$(git hash-object ../Choice-on-Quotients.tex)" = 63ec319ed6295e03f9e68cec7e45691162bf90e3
test "$(git hash-object deps/Crosswalk.lean)" = 42e4bc78e20b1056d62d739bf002eff6bce9b944
python3 fresh.py | cmp - CheckProducts.lean
sha256sum IU631*.lean CheckProducts.lean *.tsv modules.txt deps/*.lean ../Choice-on-Quotients.tex ../src/*.lean ../roster/*.lean ../roster/join/*.lean
sha256sum deps/*.olean ../src/*.olean ../roster/*.olean ../roster/join/*.olean
mapfile -t mods <modules.txt
for m in "${mods[@]}"; do
  lean "${flags[@]}" -o "$m.olean" "$m.lean"
  sha256sum "$m.lean" "$m.olean"
done
echo "Strict exit 0"
lean "${flags[@]}" CheckProducts.lean >receipts/fresh.log 2>&1
echo "Fresh exit 0"
leanchecker --verbose "${mods[@]}" >receipts/kernel.log 2>&1
echo "Kernel exit 0"
