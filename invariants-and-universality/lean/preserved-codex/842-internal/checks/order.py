from pathlib import Path
import re,sys,hashlib
root=sys.argv[1]
seen={}
def visit(m):
    if m == "Mathlib.ModelTheory.Semantics": return
    if m in seen: return
    data=Path(m+'.lean').read_bytes()
    deps=re.findall('^import ([A-Za-z0-9.]+)$',data.decode(),re.M)
    assert deps
    for d in deps: visit(d)
    seen[m]=1
    print(m,hashlib.sha256(data).hexdigest(),' '.join(deps),sep='\t')
visit(root)
