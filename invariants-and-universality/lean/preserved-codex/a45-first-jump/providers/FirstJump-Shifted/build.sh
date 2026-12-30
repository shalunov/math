#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
lean --version
sha256sum --quiet -c sources.sha256
sha256sum --quiet -c receipts/Providers.sha256
(cd "$A43"; sha256sum --quiet -c "$SHIFTED/receipts/Stock.sha256")
for m in Game Adjoin Lex Names Projection Common Decode Rows Density Condition Selection Oracle Degrees Simulation Clipping; do
  echo "Checking FirstJump.Shifted.$m"
  bash check.sh FirstJump/Shifted/"$m"
done
echo 'Checking FirstJump.Shifted'
bash check.sh FirstJump/Shifted
echo 'Checking FirstJump.Shifted.FromTransfer'
bash check.sh FirstJump/Shifted/FromTransfer
