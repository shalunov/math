#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
export LEAN_PATH="$FJROOT/build:$RROOT/build"
export LEAN_NUM_THREADS=1
out=build/selection
mkdir -p "$out"
mods=(SignedNames TransferReceiver CylinderReceiver ObservedProgram ShiftedFacts ShiftedReceiver)
for m in "${mods[@]}"; do
  echo "Checking FirstJump.$m"
  lean -DwarningAsError=true -o "build/FirstJump/$m.olean" "FirstJump/$m.lean"
done
for m in "${mods[@]}"; do sha256sum "FirstJump/$m.lean" "build/FirstJump/$m.olean"; done >"$out/Objects.sha256"
mapfile -t roots <selection-targets
{
  echo 'import FirstJump.ShiftedReceiver'
  for k in SignedNames.SignedName SignedNames.SignedLeftCE Internal.Tested ShiftedFacts.condition Majorants.Internal.L2.selected_event EstimateReceiver.Lower EstimateReceiver.Exterior EstimateReceiver.Separation CompactInternal.Covers HitInternal.Matches PackedInternal.selected PackedInternal.exponent; do
    echo "#print FirstJump.$k"
  done
  for target in "${roots[@]}";do
    echo "#check $target"
    echo "#print axioms $target"
  done
} >build/SelectionChecks.lean
lean -DwarningAsError=true build/SelectionChecks.lean >"$out/SelectionChecks.txt"
leanchecker --verbose "${mods[@]/#/FirstJump.}" >"$out/Named.txt" 2>&1
echo 'Named kernel replay exit 0' >>"$out/Named.txt"
leanchecker --fresh --verbose FirstJump.ShiftedReceiver >"$out/Fresh.txt" 2>&1
echo 'Fresh kernel replay exit 0' >>"$out/Fresh.txt"
leanexport FirstJump.ShiftedReceiver -- "${roots[@]}" >build/selection.ndjson
sha256sum build/selection.ndjson >"$out/Export.sha256"
python3 roots.py selection-targets build/selection.ndjson >"$out/Roots.tsv"
sed 's/terms.ndjson/selection.ndjson/' nanoda.json >build/selection.json
head -1 build/selection.ndjson >"$out/Independent.txt"
for cmd in 'leanchecker --from-export build/selection.ndjson' 'nanoda_bin build/selection.json' 'lean4lean --import build/selection.ndjson'; do
  read -ra args <<<"$cmd"
  echo "$cmd" >> "$out/Independent.txt"
  "${args[@]}" >>"$out/Independent.txt" 2>&1
  echo 'exit 0' >>"$out/Independent.txt"
done
