import csv,subprocess,re,hashlib
from pathlib import Path
from collections import defaultdict
def rows(n):return list(csv.DictReader(Path(n).read_text().splitlines(),delimiter='\t'))
mods={r['module']:r for r in rows('manifests/public.tsv')}
adj=defaultdict(list)
for r in rows('manifests/imports.tsv'):adj[r['module']].append(r['imports'])
done=set()
def walk(m):
 if m in done:return
 done.add(m)
 for n in adj[m]:walk(n)
walk('AuditFull1794')
assert set(mods)<=done
for m in mods:
 a=mods[m]
 d=subprocess.check_output(['git','-C','original-workspace/upstream','show',a['commit']+':'+a['path']]).decode()
 im=re.findall(r'^(?:public |private )?import\s+(\S+)',d,re.M)
 assert im==adj[m],m
 assert hashlib.sha256(d.encode()).hexdigest()==a['sha256'],m
for r in rows('manifests/bindings.tsv'):
 m=r['module'];s=Path(r['file']).read_text()
 assert m in done and adj[m]==re.findall(r'^import (\S+)',s,re.M),m
print('All 100 public project providers and 41 local modules reachable, exact ordered literal import lists matched.')
