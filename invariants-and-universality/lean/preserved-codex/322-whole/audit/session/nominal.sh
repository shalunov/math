set -eu
source env.sh
test "$(cat receipts/dependencies.exit)" = 0
test "$(ls build/*.olean|wc -l)" = 137
rc=0
lean --trust=0 -j1 -DwarningAsError=true --stdin < receipts/nominal.stdin > receipts/nominal.log 2>&1 || rc=$?
echo "$rc" >receipts/nominal.exit
tail -18 receipts/nominal.log
exit "$rc"
