#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
export LEAN_PATH="$FJROOT/build:$RROOT/build"
export LEAN_NUM_THREADS=1
out=build/receiver
mkdir -p "$out"
mods=(CodingReceiver MinimumReceiver ModelRecovery ScalarGraphReceiver ScalarContinuityReceiver EstimateReceiver)
for m in "${mods[@]}"; do
  lean -DwarningAsError=true -o "build/FirstJump/$m.olean" "FirstJump/$m.lean"
done
for m in "${mods[@]}"; do sha256sum "FirstJump/$m.lean" "build/FirstJump/$m.olean"; done >"$out/Objects.sha256"
mapfile -t roots <receiver-targets
{
  echo 'import FirstJump.EstimateReceiver'
  echo '#print FirstJump.EstimateReceiver.Lower'
  echo '#print FirstJump.EstimateReceiver.Exterior'
  echo '#print FirstJump.EstimateReceiver.Separation'
  echo '#print FirstJump.ModelRecovery.target'
  echo '#print FirstJump.ModelRecovery.Adjoins'
  for target in "${roots[@]}";do
    echo "#check $target"
    echo "#print axioms $target"
  done
} >build/ReceiverChecks.lean
lean -DwarningAsError=true build/ReceiverChecks.lean >"$out/ReceiverChecks.txt"
leanchecker --verbose "${mods[@]/#/FirstJump.}" >"$out/Named.txt" 2>&1
echo 'Named kernel replay exit 0' >>"$out/Named.txt"
leanexport FirstJump.EstimateReceiver -- "${roots[@]}" >build/receiver.ndjson
sha256sum build/receiver.ndjson >"$out/Export.sha256"
python3 roots.py receiver-targets build/receiver.ndjson >"$out/Roots.tsv"
sed 's/terms.ndjson/receiver.ndjson/' nanoda.json >build/receiver.json
head -1 build/receiver.ndjson >"$out/Independent.txt"
for cmd in 'leanchecker --from-export build/receiver.ndjson' 'nanoda_bin build/receiver.json' 'lean4lean --import build/receiver.ndjson'; do
  read -ra args <<<"$cmd"
  echo "$cmd" >> "$out/Independent.txt"
  "${args[@]}" >>"$out/Independent.txt" 2>&1
  echo 'exit 0' >>"$out/Independent.txt"
done
