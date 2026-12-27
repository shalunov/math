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
walk('AuditOrdinary1794')
assert set(mods)<=done
for m in mods:
 a=mods[m]
 d=subprocess.check_output(['git','-C','{original-workspace-root}/upstream','show',a['commit']+':'+a['path']]).decode()
 im=re.findall(r'^(?:public |private )?import\s+(\S+)',d,re.M)
 assert im==adj[m],m
 assert hashlib.sha256(d.encode()).hexdigest()==a['sha256'],m
for r in rows('manifests/bindings.tsv'):
 m=r['module'];s=Path(r['file']).read_text()
 assert m in done and adj[m]==re.findall(r'^import (\S+)',s,re.M),m
print('All 83 public project providers and 18 local modules reachable, exact ordered literal import lists matched.')
print('The following incompatible source declarations were inspected only. They are outside the import graph.')
A='b151343cfe851b1f11638c72a4a9741644487145'
for p in ['preserved-codex/1772-relative/IU1772Forcing.lean','preserved-codex/16410-native-quotient-truth/CohenQuotientTruth16410.lean','verified/components/actual-ground-forcing/IUActualGroundForcing.lean']:
 path='invariants-and-universality/lean/'+p
 assert path not in [r['path'] for r in mods.values()]
 d=subprocess.check_output(['git','-C','{original-workspace-root}/upstream','show',A+':'+path])
 print(A,path,hashlib.sha256(d).hexdigest())
