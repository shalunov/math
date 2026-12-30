#!/usr/bin/env bash
# Start with LEAN_PATH containing only pinned Mathlib and its packages.
set -euo pipefail
cd "$(dirname "$0")"
mode="${1:-all}"
dst="${OUT:-$PWD/build}"
mkdir -p "$dst/FirstJump/Estimates" "$dst/receipts"
dst="$(cd "$dst" && pwd)"
out="$dst/receipts"
project="$PWD"
base="$(cd "${PUBLIC:?Set PUBLIC}" && pwd)"
up="$(cd "${UPSTREAM:?Set UPSTREAM}" && pwd)"
(cd "$base" && sha256sum --quiet -c "$project/public.sha256")
(cd "$up" && sha256sum --quiet -c "$project/compatible.sha256")
while read -r hash path; do
    mkdir -p "$dst/$(dirname "$path")"
    cmp -s "$up/$path" "$dst/$path" || cp "$up/$path" "$dst/$path"
done <compatible.sha256
(cd "$dst" && sha256sum --quiet -c "$project/compatible.sha256")
export LEAN_PATH="$dst:$base:${LEAN_PATH:?Supply the Mathlib object paths}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
if ! lean --version | grep -q '4.35.0, .*eb6cafb7290e8bd5f2937522d8d804f58f02bafc'; then
    echo "Wrong Lean toolchain" >&2
    exit 1
fi
strict_build() {
    lean --version > "$out/build.log"
    echo "Matched public.sha256 and compatible.sha256" >> "$out/build.log"
    files=()
    while IFS= read -r mod; do files+=("FirstJump/Estimates/$mod"); done <modules
    files+=("FirstJump/Estimates")
    for mod in "${files[@]}"; do
        lean -DwarningAsError=true -o "$dst/$mod.olean" "$mod.lean" >> "$out/build.log" 2>&1
        echo "Checked $mod.lean" >> "$out/build.log"
    done
    (cd "$dst" && sha256sum FirstJump/Estimates.olean FirstJump/Estimates/*.olean) > "$out/objects.sha256"
    lean -DwarningAsError=true EstimatesCheck.lean > "$out/named.log" 2>&1
    test "$(grep -c 'depends on axioms' "$out/named.log")" -eq "$(wc -l <targets)"
    echo "Strict build and named statements exit 0" >> "$out/build.log"
}
kernel_replay() {
    LEAN_NUM_THREADS=1 leanchecker -v FirstJump.Estimates > "$out/imports.log" 2>&1
    echo "leanchecker exit 0" >> "$out/imports.log"
    lean --run EstimatesAtlas.lean "$out" --replay > "$out/atlas.log" 2>&1
    grep -q 'Fresh kernel replay and type comparison exit 0' "$out/atlas.log"
}
external_replay() {
    mapfile -t roots <targets
    leanexport FirstJump.Estimates -- "${roots[@]}" > "$dst/Estimates.ndjson"
    (cd "$dst" && sha256sum Estimates.ndjson) > "$out/export.sha256"
    python3 names.py "$dst/Estimates.ndjson" > "$out/roots.tsv"
    leanchecker --from-export "$dst/Estimates.ndjson" > "$out/export.log" 2>&1
    nanoda_bin nanoda.json < "$dst/Estimates.ndjson" > "$out/nanoda.log" 2>&1
    echo 'nanoda_bin exit 0' >> "$out/nanoda.log"
    lean4lean --import "$dst/Estimates.ndjson" > "$out/lean4lean.log" 2>&1
    echo "lean4lean exit 0" >> "$out/lean4lean.log"
}
case "$mode" in
  build) strict_build ;;
  kernel) kernel_replay ;;
  external) external_replay ;;
  all) strict_build; kernel_replay; external_replay ;;
  *) echo 'Usage: bash replay.sh [all|build|kernel|external]' >&2; exit 2 ;;
esac
echo "Checked $mode, receipts under $out"
