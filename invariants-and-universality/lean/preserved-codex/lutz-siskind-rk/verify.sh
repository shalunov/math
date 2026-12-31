#!/usr/bin/env bash
# Run from an unpacked copy with the retained donor/import roots on LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
module="${1:?supply Question4 or Baire}"
case "$module" in
  Question4) client=Check4 ;;
  Baire) client=CheckBaire ;;
  *) exit 2 ;;
esac
mkdir -p objects/RKApplications receipts
export LEAN_PATH="$PWD/objects:${LEAN_PATH:?supply donor roots}"
lean -j2 -DwarningAsError=true -o "objects/RKApplications/$module.olean" "RKApplications/$module.lean" 2>&1 | tee "receipts/$module.compile.txt"
lean -j2 -DwarningAsError=true "$client.lean" 2>&1 | tee "receipts/$module.api.txt"
python3 - "$client" "$module" <<'PY'
import sys,re,pathlib
client,m=sys.argv[1:]
checks=re.findall(r'^#print axioms (\S+)',pathlib.Path(client+'.lean').read_text(),re.M)
output=pathlib.Path('receipts/'+m+'.api.txt').read_text()
reports=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]",output)
assert len(checks)==len(reports)>0,(checks,reports)
for check,(name,ax) in zip(checks,reports):
 assert name.split('.')[-1]==check.split('.')[-1] and {a.strip() for a in ax.split(',')}<={'propext','Classical.choice','Quot.sound'},(name,ax)
print(f'{len(reports)} stock-only axiom reports')
PY
leanchecker --verbose "RKApplications.$module" 2>&1 | tee "receipts/$module.kernel.txt"
grep -Fx "replaying RKApplications.$module" "receipts/$module.kernel.txt"
echo "PASS RKApplications.$module" | tee -a "receipts/$module.kernel.txt"
