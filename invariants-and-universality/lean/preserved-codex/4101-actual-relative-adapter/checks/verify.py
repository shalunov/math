"""Check reachable sources, binary module paths, receipt sets and axiom whitelist."""
from pathlib import Path
import csv,re,hashlib,subprocess,concurrent.futures,os
root=Path(__file__).resolve().parents[1]
os.chdir(root)
def rows(name):
 return list(csv.DictReader(Path(name).open(),delimiter='\t'))
def sha(p):
 return hashlib.sha256(p.read_bytes()).hexdigest()
def blob(p):
 b=p.read_bytes()
 return hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
app="IU4101ActualRelative"
obj=Path("obj")
src=Path("src",app+".lean")
files={}
dep={}
for r in rows("metadata/math.tsv"):
 m=r["module"]
 p=Path("mathsrc",r["path"])
 assert r["git_blob"]==blob(p)
 files[m]=(p,(obj/r["path"]).with_suffix('.olean').resolve())
 dep[m]=r['imports'].split(',') if r['imports'] else []
for r in rows("metadata/closure.tsv"):
 m=r["module"]
 p=Path(r["local"])
 assert r["git_blob"]==blob(p) and r["sha256"]==sha(p)
 files[m]=(p,Path(r['existing'] or f'obj/{m}.olean').resolve())
 dep[m]=r['imports'].split(',') if r['imports'] else []
files[app]=(src,(obj/(app+'.olean')).resolve())
dep[app]=['Relative824','IU222ActualRelativeBind','IU4101DictionaryInitial']
by_path={o:m for m,(_,o) in files.items()}
assert len(by_path)==len(files)
def test(m):
 p,o=files[m]
 assert o.is_file(),o
 z=subprocess.run(['lean','--deps',str(p)],capture_output=True,text=True,check=True)
 a=[];std=[]
 for x in z.stdout.splitlines():
  n=Path(x).resolve()
  if n.is_relative_to('original-build/lib/lean'):
   if x not in std:std.append(x)
  else:
   d=by_path[n]
   if d not in a:a.append(d)
 assert sorted(dep[m])==sorted(a),(m,a,dep[m])
 return [m,blob(p),str(p.stat().st_size),sha(p),sha(o),','.join(a),','.join(std)]
with concurrent.futures.ThreadPoolExecutor(4) as pool:
 records=list(pool.map(test,files))
visited=set()
def visit(m):
 if m in visited:return
 visited.add(m)
 for n in dep[m]:visit(n)
visit(app)
assert visited==set(files),set(files)-visited
with open('metadata/verified-dag.tsv','w') as f:
 print("module\tgit_blob\tbytes\tsource_sha256\tobject_sha256\tdirect_imports\tstock",file=f)
 for row in records:print(*row,sep='\t',file=f)
for kind,count in [('imports',204),('math',91)]:
 receipts=list(Path("checks",kind).glob('*.exit'))
 assert len(receipts)==count and all(p.read_text()=='0\n' for p in receipts)
 assert all("-t 0 -DwarningAsError=true" in p.with_suffix('.log').read_text() for p in receipts)
assert Path("checks/strict.log").read_text()==''
assert all(r['exit']=='0' for r in rows("checks/exits.tsv"))
for c in ['kernel','paranoid']:
 assert Path("checks",c+".log").read_text().splitlines()==['replaying '+app]
log=Path('checks/axioms.log').read_text()
res=re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",log)
names=[app+'.'+x for x in re.findall(r'^(?:local instance|def|theorem) (\w+)',src.read_text(),re.M)]
assert sorted(names)==sorted(x for x,_ in res)
ax={x.strip() for _,r in res for x in r.split(',') if x.strip()}
assert ax <= {'propext','Quot.sound','Classical.choice'}
print('Verified 318 monograph imports (114 reused, 204 compiled), 91 package imports, 1 new module.')
print('All non-stock import edges checked by lean --deps against the exact resolved object paths.')
print('Only the new named module replayed in both kernel checks.')
print(len(names),'declarations, allowed axioms',sorted(ax))
print('Source',src,src.stat().st_size,blob(src),sha(src))
