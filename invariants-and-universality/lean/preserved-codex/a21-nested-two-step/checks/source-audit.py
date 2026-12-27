from pathlib import Path
import hashlib, re
base=Path(__file__).resolve().parent.parent
order=(base/'checks/order').read_text().split()
seen=set()
for module in order:
    path=base/'src'/(module+'.lean')
    data=path.read_bytes()
    assert data.endswith(b'\n')
    blocked=r'\b(sorry|admit|unsafe|axiom|native_decide|cheat|extern|sorryAx|implemented_by|partial|opaque)\b'
    hits=re.findall(blocked,data.decode())
    if hits: raise ValueError((path,hits))
    deps=re.findall(r'^import (\S+)',data.decode(),re.M)
    if not all(m in ['IUOverlap','IUBranch'] or m in seen for m in deps):raise ValueError((path,deps))
    print('PASS',path.relative_to(base),len(data),hashlib.sha256(data).hexdigest(),'imports',*deps)
    seen.add(module)
print("PASS",len(seen),"modules in order, no prohibited tokens in source")
