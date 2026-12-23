#!/usr/bin/env bash
# From this directory: bash replay.sh valency|sparse|measure|transport|marked|ordinal|group|product-monge
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
root="$PWD"
lane=${1:?select one lane: valency, sparse, measure, transport, marked, ordinal, group, product-monge}
case "$lane" in valency|sparse|measure|transport|marked|ordinal|group|product-monge) ;; *) echo "Unknown lane" >&2; exit 2;; esac
build_order=build-order.txt
if [[ "$lane" == product-monge ]]; then
  lane=transport-endpoints/one-target
  build_order=product-monge-build-order.txt
fi
test -f "$lane/$build_order"
lean --version | grep -F 'version 4.35.0,'
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
if [[ -z "${IU_MATHLIB_LEAN_PATH:-}" ]]; then
  # The committed Lake manifest provides the exact Mathlib and transitive pins.
  lake exe cache get
  test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
  # Build the actual imported stock modules, including those outside the usual cache.
  mapfile -t imports < <(while IFS= read -r rel; do awk '/^(public |private )?import Mathlib([.]|[[:space:]]|$)/ {print ($1 == "import" ? $2 : $3)}' "$lane/$rel"; done < "$lane/$build_order" | LC_ALL=C sort -u)
  if (("${#imports[@]}")); then lake build "${imports[@]}"; fi
  IU_MATHLIB_LEAN_PATH="$(lake env printenv LEAN_PATH)"
fi
out="$(mktemp -d "${IU_BUILD_TMP:-${TMPDIR:-/tmp}}/iu-lean-XXXXXX")"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$IU_MATHLIB_LEAN_PATH"
cd "$root/$lane"
flags=()
if [[ "$lane" == transport ]]; then flags=(-DautoImplicit=false -DrelaxedAutoImplicit=false); fi
if [[ "$build_order" == product-monge-build-order.txt ]]; then flags=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true); fi
while IFS= read -r rel; do
  if [[ -z "$rel" || "$rel" == \#* ]]; then continue; fi
  [[ "$rel" == *.lean && "$rel" != /* && "$rel" != *..* ]]
  target="$out/${rel%.lean}.olean"
  mkdir -p "$(dirname "$target")"
  printf 'Checking %s/%s\n' "$lane" "$rel"
  lean --trust=0 -j1 "${flags[@]}" -o "$target" "$rel"
done < "$build_order"
