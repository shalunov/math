#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
out=build/comparison
mkdir -p "$out"
export LEAN_NUM_THREADS=1
(
  export LEAN_PATH="$FJROOT/build:$RROOT/build"
  for n in ExactNames ModelStatement;do
    lean -DwarningAsError=true -o "build/FirstJump/$n.olean" "FirstJump/$n.lean"
  done
  {
    echo 'import FirstJump.ModelStatement'
    echo '#print FirstJump.ExactNames.Name'
    echo '#print FirstJump.ExactNames.LeftCE'
    echo '#print FirstJump.ModelStatement.SignedIV'
    for n in ExactNames.iff ModelStatement.{shared,nonbase,tested,signed,criteria,comparison,corollary};do
      echo "#check FirstJump.$n"
      echo "#print axioms FirstJump.$n"
    done
  } >build/Comparison.lean
  lean -DwarningAsError=true build/Comparison.lean >"$out/Statement.txt"
  leanchecker --verbose FirstJump.StatementAudit FirstJump.ExactNames FirstJump.ModelStatement >"$out/Named.txt" 2>&1
  echo 'Named internal replay exit 0' >>"$out/Named.txt"
)
leanchecker --verbose FirstJump.OrdinaryStatementAudit >>"$out/Named.txt" 2>&1
echo 'Named Borel replay exit 0' >>"$out/Named.txt"
for n in StatementAudit OrdinaryStatementAudit ExactNames ModelStatement;do
  sha256sum "build/FirstJump/$n.olean"
done >"$out/Objects.sha256"
