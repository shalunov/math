#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
export LEAN_PATH="$FJROOT/build:$RROOT/build"
export LEAN_NUM_THREADS=1
out=build/ad
mkdir -p "$out"
mapfile -t roots <ad-targets
mods=(ADMain ADClient)
if [[ "${1:-all}" != replay ]]; then
  for m in "${mods[@]}"; do lean -j2 -DwarningAsError=true -o "build/FirstJump/$m.olean" "FirstJump/$m.lean";done
  for m in "${mods[@]}";do sha256sum "FirstJump/$m.lean" "build/FirstJump/$m.olean";done >"$out/Objects.sha256"
  {
    echo 'import FirstJump.ADClient'
    for n in RR.Internal.{DegreeMap,MapsDegrees,OnCone} FirstJump.Internal.{ADTheorem,ADInterval,Above,AboveJump,Shared,Nonbase,Tested,TwoOpens} FirstJump.StatementAudit.{MapOnDegrees,I,II,III,IV,Program,Tests,TheoremOne} FirstJump.ExactNames.{LeftCE,Name};do echo "#print $n";done
    for n in "${roots[@]}";do echo "#check @$n";echo "#print axioms $n";done
  } >build/ADChecks.lean
  lean -DwarningAsError=true build/ADChecks.lean >"$out/ADChecks.txt"
fi
(
  leanchecker --verbose "${mods[@]/#/FirstJump.}" >"$out/Named.txt" 2>&1
  echo 'Named replay exit 0' >>"$out/Named.txt"
) &
named=$!
(
  lean --run ADAtlas.lean "$out" --replay >"$out/Fresh.txt" 2>&1
  grep -q "Fresh kernel replay and type comparison exit 0" "$out/Fresh.txt"
  gzip -nc "$out/terms.tsv" >"$out/terms.tsv.gz"
  echo 'Fresh replay exit 0' >>"$out/Fresh.txt"
) &
fresh=$!
leanexport FirstJump.ADClient -- "${roots[@]}" >build/ad.ndjson
sha256sum build/ad.ndjson >"$out/Export.sha256"
python3 roots.py ad-targets build/ad.ndjson >"$out/Roots.tsv"
sed 's/terms.ndjson/ad.ndjson/' nanoda.json >build/ad.json
head -1 build/ad.ndjson >"$out/Independent.txt"
for cmd in 'leanchecker --from-export build/ad.ndjson' 'nanoda_bin build/ad.json' 'lean4lean --import build/ad.ndjson';do
  read -ra args <<<"$cmd"
  echo "$cmd" >> "$out/Independent.txt"
  "${args[@]}" >>"$out/Independent.txt" 2>&1
  echo 'exit 0' >>"$out/Independent.txt"
done
wait "$fresh"
wait "$named"
