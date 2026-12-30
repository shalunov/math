#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
export LEAN_PATH="$FJROOT/build:$RROOT/build"
export LEAN_NUM_THREADS=1
out=build/model
mkdir -p "$out"
mods=(BoundInternal HitInternal JointInternal SlackInternal TrialsInternal CompactInternal ReadbackInternal)
if [[ "${1:-all}" != replay ]]; then
  for m in "${mods[@]}"; do
    echo "FirstJump.$m"
    lean -DwarningAsError=true -o "build/FirstJump/$m.olean" "FirstJump/$m.lean" >"build/$m.log" ||
      { cat "build/$m.log"; exit 1; }
  done
fi
for m in "${mods[@]}"; do sha256sum "FirstJump/$m.lean" "build/FirstJump/$m.olean"; done >"$out/ModelObjects.sha256"
lean -DwarningAsError=true ModelChecks.lean >"$out/ModelChecks.txt"
leanchecker --verbose "${mods[@]/#/FirstJump.}" >"$out/Named.txt" 2>&1
echo 'Named kernel replay exit 0' >>"$out/Named.txt"
leanchecker --fresh --verbose FirstJump.ReadbackInternal >"$out/Fresh.txt" 2>&1
echo 'Fresh kernel replay exit 0' >>"$out/Fresh.txt"
mapfile -t roots <model-targets
leanexport FirstJump.ReadbackInternal -- "${roots[@]}" >build/model.ndjson
sha256sum build/model.ndjson >"$out/Export.sha256"
python3 roots.py model-targets build/model.ndjson >"$out/Roots.tsv"
sed 's/terms.ndjson/model.ndjson/' nanoda.json >build/model.json
head -1 build/model.ndjson >"$out/Independent.txt"
for cmd in 'leanchecker --from-export build/model.ndjson' 'nanoda_bin build/model.json' 'lean4lean --import build/model.ndjson'; do
  read -ra args <<<"$cmd"
  echo "$cmd" >> "$out/Independent.txt"
  "${args[@]}" >>"$out/Independent.txt" 2>&1
  echo 'exit 0' >>"$out/Independent.txt"
done
