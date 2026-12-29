#!/usr/bin/env bash
# Replay the checked A.4.3 sources. See README for dependency setup.
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
export LEAN_NUM_THREADS=2
mkdir -p build/RR logs/final logs/replay
out=logs/replay
mode="${1:-all}"
case "$mode" in
  providers|build|clients|kernel|fresh|all) ;;
  *) echo 'Use providers, build, clients, kernel, fresh or all.' >&2; exit 2;;
esac
python3 prepare.py
python3 prepare.py --stock
python3 atlas.py --inputs
lean --version | tee "$out/Lean.txt"
grep -q eb6cafb7290e8bd5f2937522d8d804f58f02bafc "$out/Lean.txt"
if [[ $mode == all || $mode == providers ]]; then
  mapfile -t roots <stock-targets
  make -j"${JOBS:-3}" -f StrictStock.mk "${roots[@]}" | tee "$out/StockBuild.txt"
  sha256sum --quiet -c pins/StockObjects.sha256
  sha256sum --quiet -c pins/StockParts.sha256
fi
if [[ $mode == all || $mode == build ]]; then
  python3 final-make.py >logs/Final.mk
  make -j"${JOBS:-3}" -f logs/Final.mk all | tee "$out/LocalBuild.txt"
  make -q -f logs/Final.mk all
  sha256sum --quiet -c pins/WalkObjects.sha256
  sha256sum --quiet -c pins/ExtractionObjects.sha256
  sha256sum --quiet -c pins/object-sha256.txt
  sha256sum --quiet -c evidence/LocalObjects.sha256
  echo 'Strict source and object checks passed'
fi
if [[ $mode == all || $mode == clients ]]; then
  LEAN_PATH="$RROOT/build" lean -j2 -DwarningAsError=true InternalCheck.lean >"$out/InternalCheck.txt"
  lean -j2 -DwarningAsError=true PrintedCheck.lean >"$out/PrintedCheck.txt"
  lean -j2 -DwarningAsError=true Endpoint.lean >"$out/Endpoint.txt"
  lean -j2 -DwarningAsError=true AllAxioms.lean >"$out/Axioms.txt"
  for t in InternalCheck PrintedCheck Endpoint Axioms; do cmp "$out/$t.txt" "evidence/$t.txt"; done
  tail -1 "$out/Axioms.txt"
fi
if [[ $mode == all || $mode == kernel ]]; then
  LEAN_NUM_THREADS=1 leanchecker --verbose RR.EditionXII RR.Sacks RR.Borel RR.ModelA43 \
    RR.ModelDegreeGraph RR.ModelExtraction RR.ModelJointRecovery RR.ModelRecoveredRun \
    GridBridge BumpNames LawProgramBridge InternalCheck PrintedCheck >"$out/NamedReplay.txt"
  echo 'Named kernel replay exit 0' >>"$out/NamedReplay.txt"
  cmp "$out/NamedReplay.txt" evidence/NamedReplay.txt
  lean -DwarningAsError=true --run KernelAtlas.lean "$out" --replay >"$out/Kernel.txt" 2>&1
  cmp "$out/Kernel.txt" evidence/Kernel.txt
  cmp "$out/terms.tsv" evidence/terms.tsv
  tail -1 "$out/Kernel.txt"
fi
if [[ $mode == all || $mode == fresh ]]; then
  LEAN_PATH="$RROOT/build" leanchecker --fresh --verbose InternalCheck >"$out/InternalFresh.txt" 2>&1
  echo 'InternalCheck empty kernel replay exit 0' >>"$out/InternalFresh.txt"
  cmp "$out/InternalFresh.txt" evidence/InternalFresh.txt
  tail -1 "$out/InternalFresh.txt"
fi
if [[ $mode == all ]]; then
  python3 atlas.py "$out"
  for t in modules providers reach use; do cmp "$out/$t.tsv" "evidence/$t.tsv"; done
fi
