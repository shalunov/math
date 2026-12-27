#!/bin/bash
set -eu
mapfile -t names < receipts/export-targets.txt
test "${#names[@]}" -eq 2
rc=0
leanexport IU322InternalAD -- "${names[@]}" > closure.jsonl 2>receipts/export.log || rc=$?
echo $rc > receipts/export.exit
if [ "$rc" -ne 0 ]; then cat receipts/export.log; exit "$rc"; fi
sha256sum closure.jsonl > receipts/export-digest.txt
wc -cl closure.jsonl >> receipts/export-digest.txt
leanchecker --from-export closure.jsonl > receipts/stock-empty.log 2>&1 || rc=$?
echo $rc > receipts/stock-empty.exit
cat receipts/stock-empty.log
if [ "$rc" -ne 0 ]; then exit "$rc"; fi
python3 audit/export_names.py >receipts/export-names.log 2>&1 || rc=$?
echo $rc >receipts/export-names.exit
cat receipts/export-names.log
exit "$rc"
