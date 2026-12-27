from pathlib import Path
from hashlib import sha256
from subprocess import check_output as run
import re,csv
def data(n):return Path(n).read_bytes()
def sha(d):return sha256(d).hexdigest()
def read(n):return list(csv.DictReader(data(n).decode().splitlines(),delimiter='\t'))
def tsv(n,h,a):
 Path(n).write_text(h.replace(' ','\t')+'\n'+''.join('\t'.join(map(str,r))+'\n' for r in a))
order=data('order').decode().splitlines()
audit='AuditFull1794'
names=order+[audit]
assert len(set(order))==40 and len(names)==len(list(Path('src').glob('*.lean')))
for fn,mods in [('strict',order),('named',order)]:
 assert data('verified/'+fn+'.tsv').decode()==''.join(m+'\t0\n' for m in mods)
assert data('verified/audit-status.tsv')==b'AuditFull1794\t0\t0\n'
assert data('verified/fresh.tsv')==b'fresh\tIUFullNameProducer1794\t0\n'
assert data('verified/IUFullNameProducer1794.fresh')==b'replaying IUFullNameProducer1794 with --fresh\n'
d=data('verified/'+audit+'.log').decode()
assert not re.search('error:|warning:|sorryAx|native_decide',d)
a=dict(re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",d,re.M))
dec=read('manifests/declarations.tsv')
assert list(a)==[r['declaration'] for r in dec]
allowed={'Classical.choice','Quot.sound','propext'}
rows=[]
for r in dec:
 n=r['declaration'];v=set(x.strip() for x in a[n].split(',') if x)
 assert v<=allowed,n
 if n.endswith('_17_9_4'):assert v==allowed
 rows.append([*r.values(),','.join(sorted(v)) or 'none'])
tsv('manifests/axioms.tsv','module kind declaration axioms',rows)
modules=[x[7:] for x in d.splitlines() if x.startswith('module\t')]
providers=read('manifests/providers.tsv')
base=[r['module'] for r in providers]
assert modules==base+order
assert len(set(modules))==2735
assert 'AuditOrdinary1794' not in modules and 'AuditInternal1794' not in modules and 'AuditFaceDomain1794' not in modules
assert len(read('manifests/public.tsv'))==100
imports=read('manifests/provider-imports.tsv')
links=[list(r.values()) for r in imports]
for m,n in links:assert m in base and n in base,(m,n)
new=[];proof=b'';allcode=b''
for i,m in enumerate(names):
 path='src/'+m+'.lean';s=data(path);allcode+=s
 if m!=audit:
  assert not data('verified/'+m+'.log')
  proof+=s
  assert not re.search(rb'\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b',s)
 assert data('verified/'+m+'.kernel')==('replaying '+m+'\n').encode()
 deps=re.findall(r'^import (\S+)',s.decode(),re.M)
 assert deps==[modules[len(base)+i-1]],(m,deps)
 links.append([m,deps[0]])
 codehash=sha(data('clean/'+m+'.olean'))
 blob=run(['git','hash-object','--stdin'],input=s).decode().strip()
 new.append([m,path,len(s),sha(s),blob,codehash,deps[0],0,0])
tsv('manifests/bindings.tsv','module file bytes source_sha256 git_blob olean_sha256 direct_import strict_status named_status',new)
tsv('manifests/imports.tsv','module imports',links)
tsv('manifests/closure.tsv','order module source relative_path sha256 olean_sha256',
 [list(r.values()) for r in providers]+[[i+len(providers)+1,r[0],'new',r[1],r[3],r[5]] for i,r in enumerate(new)])
print('Imported module inventory:',len(modules),'=',len(providers),'+',len(order),'proof modules')
print('All nominal provider source and olean hashes checked; see provider-check.log')
print('Named declarations:',len(a),'including',sum(r['kind']=='theorem' for r in dec),'theorems')
print('Only standard axioms:',', '.join(sorted(allowed)))
print('Strict and named replay:',len(names),'modules; fresh: IUFullNameProducer1794')
print('Proof sources in order',len(proof),sha(proof))
print('Including audit last',len(allcode),sha(allcode))
