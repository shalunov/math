"""Fetch the exact public dependency closure into a new base directory or validate an existing one."""
from pathlib import Path
from hashlib import sha1, sha256
from urllib.request import urlopen
root=Path(__file__).resolve().parents[1]
base=root/'base'
base.mkdir(exist_ok=True)
url='https://raw.githubusercontent.com/shalunov/math/28ac933f555c53418085573cb69302ed132ea0ac/invariants-and-universality/lean/preserved-codex/4103-ordinal-ad/'
for line in (root/'checks/base-identities.txt').read_text().splitlines():
    blob,digest,size,name=line.split()
    target=base/name
    if target.exists():
        data=target.read_bytes()
    else:
        with urlopen(url+name,timeout=90) as r: data=r.read()
    if len(data)!=int(size) or sha256(data).hexdigest()!=digest or sha1(b'blob '+size.encode()+b'\0'+data).hexdigest()!=blob:
        raise SystemExit('identity mismatch at '+name)
    if not target.exists():
        with open(target,'xb') as f: f.write(data)
    print('verified',name,blob)
