#!/bin/sh
set -eu
cd "$(dirname "$0")"/lean
mkdir -p build
export LEAN_PATH="$PWD/build:$LEAN_PATH"
export LEAN_NUM_THREADS=1
for n in RepairGrover RepairCollisions RepairCosts RepairProgram RepairCell RepairRounds RepairRisk RepairSchedule RepairLottery RepairUniversal RepairPhysical RepairRouting RepairGates RepairOutput RepairCompiler RepairCommunicate RepairBasis RepairService SeedCut SeedNetwork SeedFilter SeedScale SeedInstrument SeedSelect SeedTesting SeedState SeedUniform BellHash BellVolume BellCode BellTail BellTransform BellFourier BellSplit BellOutcome BellBranch BellTwirl BellTensor BellTrace BellDistill BellTeleport BellSide RateState RateClose RatePartition RateFactors RatePartial RateProject RateOps RateRelabel RateTensor RateGrid RatePlan RateService RateIdeal RateBank TreeStockProof; do
  lean -j1 -o "build/$n.olean" "$n.lean"
done
