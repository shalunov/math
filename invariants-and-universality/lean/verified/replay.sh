#!/usr/bin/env bash
# Replay one independently checked group of numbered monograph results.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
root="$PWD"
case "${1:-}" in transport|universality|measure-followup|algebra-followup|synthesis|rectangles|halfway-colors|halfway-forest|halfway-rectangles|halfway-counts|halfway-table|halfway-compact|halfway-axis|halfway-matching|halfway-placement|halfway-stabilizers|halfway-forest-bounds|halfway-compact-products|halfway-marked-freeze|halfway-smooth|halfway-graphs|halfway-ranks|halfway-graphs-marginals|halfway-relative-measure|halfway-pure-band|halfway-measure-geometry|halfway-graph-alternatives|halfway-prior-cost|halfway-tensor|halfway-host|halfway-fieldcuts|halfway-menu|halfway-junction|post-halfway-open-joining|post-halfway-invariants|post-halfway-small-forcing|post-halfway-ideal-choice|post-halfway-coherent-schedules|post-halfway-degree-laws|post-halfway-named-history|post-halfway-measure-entropy|post-halfway-compact-choice|post-halfway-active-middle|post-halfway-joint-class) lane="$1";; *) echo "Usage: bash verified/replay.sh transport|universality|measure-followup|algebra-followup|synthesis|rectangles|halfway-colors|halfway-forest|halfway-rectangles|halfway-counts|halfway-table|halfway-compact|halfway-axis|halfway-matching|halfway-placement|halfway-stabilizers|halfway-forest-bounds|halfway-compact-products|halfway-marked-freeze|halfway-smooth|halfway-graphs|halfway-ranks|halfway-graphs-marginals|halfway-relative-measure|halfway-pure-band|halfway-measure-geometry|halfway-graph-alternatives|halfway-prior-cost|halfway-tensor|halfway-host|halfway-fieldcuts|halfway-menu|halfway-junction|post-halfway-open-joining|post-halfway-invariants|post-halfway-small-forcing|post-halfway-ideal-choice|post-halfway-coherent-schedules|post-halfway-degree-laws|post-halfway-named-history|post-halfway-measure-entropy|post-halfway-compact-choice|post-halfway-active-middle|post-halfway-joint-class" >&2; exit 2;; esac
order="$root/verified/$lane-order.tsv"
test -f "$order"
lean --version | grep -F 'version 4.35.0,'
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
if [[ -z "${IU_MATHLIB_LEAN_PATH:-}" ]]; then
  lake exe cache get
  test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
  mapfile -t stock < <(while IFS=$'\t' read -r module src; do
    awk '/^((public|private|meta) )*import (all )?Mathlib([.]|[[:space:]]|$)/ {print $NF}' "$src"
  done < "$order" | LC_ALL=C sort -u)
  if (("${#stock[@]}")); then lake build "${stock[@]}"; fi
  IU_MATHLIB_LEAN_PATH="$(lake env printenv LEAN_PATH)"
fi
out="$(mktemp -d "${IU_BUILD_TMP:-${TMPDIR:-/tmp}}/iu-verified-XXXXXX")"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out/obj:$IU_MATHLIB_LEAN_PATH"
while IFS=$'\t' read -r module source; do
  [[ "$module" =~ ^[A-Za-z_][A-Za-z0-9_\.]*$ && "$source" == *.lean && "$source" != /* && "$source" != *..* ]]
  file="${module//./\/}.lean"
  mkdir -p "$out/src/$(dirname "$file")" "$out/obj/$(dirname "$file")"
  cp "$root/$source" "$out/src/$file"
  echo "Checking $module"
  (cd "$out/src" && lean --trust=0 -j1 -o "$out/obj/${file%.lean}.olean" "$file")
done < "$order"
