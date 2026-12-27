#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
: "${DONOR:?set DONOR to the absolute path of the authenticated SmoothTreeFamily root}"
: "${LEAN_PATH:?put the pinned stock dependency roots in LEAN_PATH}"
sha256sum -c SHA256SUMS
sha256sum -c source.sha256
sha256sum -c receipts.sha256
python3 checks/source-audit.py
mapfile -t mods < checks/order
bash checks/strict.sh "${mods[@]}"
bash checks/modules.sh "${mods[@]}"
export LEAN_PATH="$PWD/verified:$DONOR/verified:$LEAN_PATH" LEAN_NUM_THREADS=2
lean --trust=0 -j2 -DwarningAsError=true --run checks/NamedReplay.lean "${mods[@]}"
lean --trust=0 -j2 -DwarningAsError=true checks/Axioms.lean
lean --trust=0 -j2 -DwarningAsError=true --run checks/Providers.lean |
  diff - <(tail -n +2 providers.tsv | cut -f2)
