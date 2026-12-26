#!/bin/bash
set -eu
tail -n +2 receipts/constants.tsv | cut -f2 > receipts/targets.txt
mapfile -t names < receipts/targets.txt
test "${#names[@]}" -eq 110
rc=0
leanexport IU322Conditional -- "${names[@]}" > closure.jsonl 2>receipts/export.log || rc=$?
echo $rc > receipts/export.exit
if [ "$rc" -ne 0 ]; then cat receipts/export.log; exit "$rc"; fi
sha256sum closure.jsonl > receipts/export-digest.txt
wc -cl closure.jsonl >> receipts/export-digest.txt
leanchecker --from-export closure.jsonl > receipts/stock-empty.log 2>&1 || rc=$?
echo $rc > receipts/stock-empty.exit
cat receipts/stock-empty.log
exit "$rc"
