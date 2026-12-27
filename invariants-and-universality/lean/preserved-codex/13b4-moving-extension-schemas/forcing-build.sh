set -euo pipefail
source original-workspace/termwf/moving/env.sh
python3 - <<'PY'
import json,hashlib,re
from pathlib import Path
ms=set()
for p in json.load(open('forcing-pins.json')):
 f=Path('providers')/(p['module']+'.lean')
 b=f.read_bytes()
 assert p['git_blob']==hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
 assert p['sha256']==hashlib.sha256(b).hexdigest()
 assert set(re.findall(r'^import (\S+)',b.decode(),re.M))<=ms|{'Mathlib.SetTheory.ZFC.Basic','Mathlib.SetTheory.ZFC.Rank'}
 ms.add(p['module'])
 print(f,p['git_blob'],p['sha256'])
for n,h in [('Basic','40282632303b36689122182f0b8612c985c58f702906159551359e293f7e44b7'),('Rank','f47f7b6e82f77b9f9587d4eb5e1fbaf2a8a47eed0123c56163cdac6ab92463da')]:
 assert hashlib.sha256(Path('../mathlib/Mathlib/SetTheory/ZFC/'+n+'.lean').read_bytes()).hexdigest()==h
PY
for name in $(python3 -c "import json; print(' '.join(i['module'] for i in json.load(open('forcing-pins.json'))))"); do
  test ! -e "objects/$name.olean"
  echo "lean ${opt[*]} -R providers -o objects/$name.olean providers/$name.lean"
  lean "${opt[@]}" -R providers -o "objects/$name.olean" "providers/$name.lean"
  echo '[exit 0]'
  sha256sum "objects/$name.olean"
done
