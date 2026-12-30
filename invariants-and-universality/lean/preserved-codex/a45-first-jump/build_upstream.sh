#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/upstream
source env.sh
export LEAN_NUM_THREADS=2
mkdir -p logs/final build/RR
make -j3 -f StrictStock.mk build/IUYuJumpDock.olean build/IUYuStageTiles.olean build/IUYuStageNames.olean build/IUYuMassQueries.olean build/FixedPointTheorems/brouwer.olean > ../evidence/StockBuild.log 2>&1
make -j2 -f StrictStock.mk $(cat stock-targets) >> ../evidence/StockBuild.log 2>&1
sha256sum --quiet -c pins/StockObjects.sha256
sha256sum --quiet -c pins/StockParts.sha256
python3 final-make.py >logs/Final.mk
make -f logs/Final.mk -j3 build/RR/Interfaces.olean build/RR/Graph.olean build/RR/Jump.olean build/RR/Mass.olean build/RR/Universal.olean build/RR/Binary.olean build/RR/ModelCone.olean all > ../evidence/LocalBuild.log 2>&1
sha256sum --quiet -c evidence/LocalObjects.sha256
