#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
project="$PWD"
mode="${1:-all}"
dst="${OUT:-$project/build}"
mkdir -p "$dst/FirstJump/Internal/Estimates" "$dst/receipts"
dst="$(cd "$dst" && pwd)"
out="$dst/receipts"
base="$(cd "${PUBLIC:?Set PUBLIC to the pinned A.4.3 directory}" && pwd)"
(cd "$base" && sha256sum --quiet -c "$project/public-sources.sha256" && sha256sum --quiet -c "$project/public.sha256")
(cd "$dst" && sed 's|  build/|  |' "$project/upstream-objects.sha256" | sha256sum --quiet --check -)
export LEAN_PATH="$dst:$base/build"
export LEAN_NUM_THREADS=2
if ! lean --version | grep -q '4.35.0, .*eb6cafb7290e8bd5f2937522d8d804f58f02bafc'; then
    echo "Wrong Lean toolchain" >&2
    exit 1
fi
strict_build() {
    lean --version > "$out/build.log"
    files=()
    while IFS= read -r mod; do files+=("FirstJump/Internal/Estimates/$mod"); done <modules
    files+=("FirstJump/Internal/Estimates")
    for mod in "${files[@]}"; do
        lean -DwarningAsError=true -o "$dst/$mod.olean" "$mod.lean" >> "$out/build.log" 2>&1
        echo "Checked $mod.lean" >> "$out/build.log"
    done
    (cd "$dst" && sha256sum FirstJump/Internal/Estimates.olean FirstJump/Internal/Estimates/*.olean) > "$out/objects.sha256"
    lean -j2 -DwarningAsError=true ReceiverCheck.lean > "$out/client.log" 2>&1
    lean -DwarningAsError=true EstimatesCheck.lean > "$out/named.log" 2>&1
    test "$(grep -c 'depends on axioms' "$out/named.log")" -eq "$(wc -l <targets)"
    echo "Strict build and named statements exit 0" >> "$out/build.log"
}
kernel_replay() {
    LEAN_NUM_THREADS=1 leanchecker -v FirstJump.Internal.Estimates > "$out/imports.log" 2>&1
    echo "leanchecker exit 0" >> "$out/imports.log"
    lean --run EstimatesAtlas.lean "$out" --replay > "$out/atlas.log" 2>&1
    grep -q 'Fresh kernel replay and type comparison exit 0' "$out/atlas.log"
    python3 essential.py "$out" > "$out/direct.tsv"
}
external_replay() {
    mapfile -t roots <targets
    leanexport FirstJump.Internal.Estimates -- "${roots[@]}" > "$dst/Estimates.ndjson"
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
