#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum --quiet -c wm/evidence/Source.sha256
out="${COHEN_MODEL_OUT:-$(mktemp -d)}"
mkdir -p "$out/CohenInternal"
export LEAN_PATH="$out:$LEAN_PATH"
modules=(Open Native Matrix Boolean Programs Stitch Failure Weak Lottery Category Edges History Rule Banks Strict Steps Parse Tuple Experiment WeakWord Pair WeakDef Consequence Closure Defined Prefix Persistence CategoryDraw MeasureDraw Decoder Countable Intersection Indices Suffix Uniform Avoidance Cylinders Project Compact Majority ProjectionTable Semantics Search CheckedChoice Budget Forward SearchFailure Baire Meeting Rectangle Intersects FirstPlayer CategoryLocal RelativeBound Relative High HighDef Localize LocalSuffix Obstruction Fibers Samples Bins Realized CategoryTable RowBudget CategoryPath AllCategory Reverse ReverseCost MixedTable ReverseBudget MixedBudget FullMass OpenMajority Decision Atom Decay Varying SingleBin Quarter TailMass TailOpen MixedPath Transpose ClopenMarkov Tickets CommonHorizon FairTickets Series LotteryStep Averaging SuffixCount Adversary Codes Changes Omissions AllBins RowsCode RowGuard RowLottery PairTags CategoryEnd BinCode Rivals Deadline Skip Selected BinHorizon MixedEnd Word)
for f in "${modules[@]}"; do
  lean -j2 -DwarningAsError=true -o "$out/CohenInternal/$f.olean" "CohenInternal/$f.lean"
done
lean -j2 -DwarningAsError=true wm/Client.lean >"$out/Client.txt"
cmp "$out/Client.txt" wm/evidence/Client.txt
lean -j2 -DwarningAsError=true wm/Interfaces.lean >"$out/Interfaces.txt"
cmp "$out/Interfaces.txt" wm/evidence/Interfaces.txt
LEAN_NUM_THREADS=1 leanchecker -v "${modules[@]/#/CohenInternal.}"
