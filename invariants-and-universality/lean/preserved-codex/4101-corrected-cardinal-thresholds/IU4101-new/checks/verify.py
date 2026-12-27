"""Verify the exact source closure and the named original receipts from IU4101-new."""
from pathlib import Path
import re, hashlib, csv
def check(path,row):
    b=Path(path).read_bytes()
    assert len(b)==int(row["bytes"]),path
    assert hashlib.sha256(b).hexdigest()==row["sha256"],path
    assert hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==row["git_blob"],path
    return b
def rows(path):
    with open(path) as f:yield from csv.DictReader(f,delimiter="\t")
deps={}
for file in ["public.tsv","checks/new.tsv"]:
    for row in rows(file):
        p=row["local_path"]
        m=row["module"]
        assert Path(p).stem==m and m not in deps,m
        b=check(p,row)
        names=re.findall(r"^import\s+([A-Za-z0-9_]+)", b.decode(),re.M)
        names=[n for n in names if n!="Init"]
        assert ",".join(names)==row["imports"],(p,names,row["imports"])
        assert all(n in deps for n in names),m
        deps[m]=names
visited=set()
def visit(m):
    if m in visited:return
    visited.add(m)
    for n in deps[m]:visit(n)
visit("IU4101Cardinal")
assert set(deps)==visited,set(deps)-visited
print("Dependency closure verified",len(visited),"modules")
for r in rows("checks/manifest-pins.tsv"):
    check(Path("manifests")/r["path_under_manifests"],r)
print("Public manifests and receipt pins verified")
