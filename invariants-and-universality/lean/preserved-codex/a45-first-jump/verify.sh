#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
out=build/receipts
mkdir -p "$out" build/FirstJump
lean --version > "$out/Lean.txt"
grep -Fq eb6cafb7290e8bd5f2937522d8d804f58f02bafc "$out/Lean.txt"
sha256sum --quiet -c provider-sources.sha256
(cd upstream
 sha256sum --quiet -c pins/StockObjects.sha256
 sha256sum --quiet -c pins/StockParts.sha256
 sha256sum --quiet -c evidence/LocalObjects.sha256)
if grep -Ewn 'sorry|axiom|admit|native_decide|unsafe|opaque' FirstJump/*.lean; then exit 1; fi
mods=(InternalCore GenericInternal SimulationInternal AttainmentInternal InternalSpec AD SingletonInternal CutsInternal MassInternal PackedInternal InternalClient
  Conditioned Observations ObservationLaw OpenCover Code Tables Simulation Effective Attainment Recovery
  Statements Ordinary Generic Borel Assemble MinimaBridge MajorBridge TransferBridge OrdinaryClient Check
  EstimatesBridge ShiftedBridge Theorem MainClient)
case "${1:-all}" in
all|build)
  for m in "${mods[@]}"; do
    echo "FirstJump.$m"
    lean -j2 -DwarningAsError=true -o "build/FirstJump/$m.olean" "FirstJump/$m.lean" >"build/$m.log" ||
      { cat "build/$m.log"; exit 1; }
  done
  ;;
kernel|named) ;;
*) exit 1;;
esac
cp build/{OrdinaryClient,InternalClient,Check,MainClient}.log "$out/"
lean -DwarningAsError=true CutChecks.lean >"$out/Cuts.txt"
{
  for m in "${mods[@]}" Coding Scalar Majorants Estimates Shifted Minima Transfer; do
    sha256sum "build/FirstJump/$m.olean"
  done
  sha256sum build/FirstJump/*/*.olean build/Gametheory/*.olean
} >"$out/Objects.sha256"
if [[ "${1:-all}" == build ]]; then exit 0; fi
if [[ "${1:-all}" != kernel ]]; then
  LEAN_NUM_THREADS=1 leanchecker --verbose "${mods[@]/#/FirstJump.}" >"$out/Named.txt" 2>&1
  echo "Named kernel replay exit 0" >>"$out/Named.txt"
  LEAN_PATH="$FJROOT/build:$RROOT/build" LEAN_NUM_THREADS=1 leanchecker --fresh --verbose FirstJump.InternalClient >"$out/InternalFresh.txt" 2>&1
  echo "Internal fresh kernel replay exit 0" >>"$out/InternalFresh.txt"
  LEAN_PATH="$FJROOT/build:$RROOT/build" LEAN_NUM_THREADS=1 leanchecker --fresh --verbose FirstJump.CutsInternal >"$out/CutsFresh.txt" 2>&1
  echo "Internal cut replay exit 0" >>"$out/CutsFresh.txt"
fi
if [[ "${1:-all}" != named ]]; then
  lean -DwarningAsError=true --run IntegrationAtlas.lean "$out" --replay >"$out/Kernel.txt" 2>&1
  tail -20 "$out/Kernel.txt"
fi
