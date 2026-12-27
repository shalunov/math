from pathlib import Path as P
import hashlib, os, subprocess, collections, re

base = P(__file__).resolve().parent.parent
os.chdir(base)
finite=P(os.environ['FINITE'])
smooth=P(os.environ['SMOOTH'])
ml=P(os.environ['ML'])
lean=P(subprocess.check_output(['lean','--print-prefix'],text=True).strip())
def sha(path):
    with open(path,'rb') as fp:
        h=hashlib.sha256()
        for block in iter(lambda:fp.read(2**20),b''): h.update(block)
        return h.hexdigest()
def git(data):
    return hashlib.sha1(('blob %s'%len(data)).encode()+bytes(1)+data).hexdigest()
def table(name,rows):
    with open(name,'w') as fp:
        for r in rows: print(*r,sep='\t',file=fp)
new=P('checks/order').read_text().split()
allmods=P('modules-order').read_text().split()
assert len(allmods)==len(set(allmods)) and len(new)==len(set(new)) and set(new)<=set(allmods)
pins=(finite/'pins.tsv').read_text().splitlines()
assert pins[-1].split('\t')[1]==sha(finite/'source.sha256')
assert pins[-2].split('\t')[1]==sha(smooth/'source.sha256')
pins=pins[:-2]+['smooth\t'+sha(smooth/'source.sha256')+'\tIUA21/src','finite\t'+sha(finite/'source.sha256')+'\tContinuation/src','spacer\t'+sha('source.sha256')+'\tsrc']
P('pins.tsv').write_text('\n'.join(pins)+'\n')
old={r[1]:r[2:] for r in (line.split('\t') for line in (finite/'providers.tsv').read_text().splitlines()[1:])}
roots={'spacer':base/'src','smooth':smooth/'src','finite':finite/'src','Mathlib':ml,'Lean':lean/'src/lean'}
libraries=[base/'verified',finite/'verified',smooth/'verified',*(P(p) for p in os.environ['PROVIDERS'].split(':') if p),lean/'lib/lean']
providers=[['ordinal','module','provider','relative_source_path','source_sha256']]
objects=[['ordinal','module','provider','lib_path','bytes','sha256']]
counter=collections.Counter()
for i,m in enumerate(allmods,1):
    if m in new:
        assert m not in old
        tag='spacer'; name=m+'.lean'; digest=sha(base/'src'/name)
    else:
        tag,name,digest=old[m]
        if tag=='delta':tag='finite'
    root=roots.get(tag,ml/'.lake/packages'/tag)
    assert sha(root/name)==digest,(m,tag,name)
    providers.append([i,m,tag,name,digest])
    counter[tag]+=1
    rel=m.replace('.','/')+'.olean'
    lib=next(l for l in libraries if (l/rel).is_file())
    if tag in ('spacer','smooth','finite'):assert lib==root.parent/'verified'
    for part in ('','.server','.private'):
        path=lib/(rel+part)
        if path.is_file():objects.append([i,m,tag,rel+part,path.stat().st_size,sha(path)])
table('providers.tsv',providers)
table('provider-objects.tsv',objects)
print('PASS verified source hashes for all imported modules',len(providers)-1,counter)
print('PASS ordered object hashes including available private and server olean parts',len(objects)-1)
compiled='\n'.join(f.read_text() for f in P('receipts').glob('compiler*.log'))
kernel='\n'.join(f.read_text() for f in P('receipts').glob('kernel*.log'))
assert 'warning:' not in compiled and 'error:' not in compiled
rows=[['index','module','lines','source_bytes','source_sha256','source_git_blob','olean_bytes','olean_sha256']]
for i,m in enumerate(new,1):
    s=P('src')/(m+'.lean');data=s.read_bytes()
    obj=P('verified')/(m+'.olean')
    assert compiled.splitlines().count('PASS compiler exit 0 '+m)==1
    assert kernel.splitlines().count('PASS kernel replay from imports exit 0 '+m)==1
    assert sha(s)+'  '+s.name in compiled and sha(s)+'  '+s.name in kernel
    assert sha(obj)+'  ../'+str(obj) in kernel
    assert sha(s)+'  '+str(s) in P('source.sha256').read_text()
    assert sha(obj)+'  '+str(obj) in P('objects.sha256').read_text()
    assert git(data)==subprocess.check_output(['git','hash-object','--no-filters',s],text=True).strip()
    rows.append([i,m,data.count(b'\n'),len(data),sha(s),git(data),obj.stat().st_size,sha(obj)])
table('lengths.tsv',rows)
print('PASS compiled and kernel checked source/object hashes',len(new),'modules',sum(r[3] for r in rows[1:]),'source bytes')
assert counter['finite']==17 and counter['smooth']==12 and counter['spacer']==7
repo='shalunov/math'
rev='e2b1da130e2b93a155780124c37f78d1544f482e'
srcbase='invariants-and-universality/lean/preserved-codex/a21-smooth-symbolic/'
frozen=[['ordinal','module','provider','public_repo','commit','source_pathspec','source_git_blob','source_bytes','source_sha256','object_path','object_bytes','object_sha256']]
for i,m,tag,name,digest in providers[1:]:
    if tag not in ('smooth','finite'): continue
    p=roots[tag]/name
    binary=roots[tag].parent/'verified'/(m+'.olean')
    spec=srcbase+'symbolic/src/'+name if tag=='finite' else ':(glob)'+srcbase+'**/'+name
    frozen.append([i,m,tag,repo,rev,spec,git(p.read_bytes()),p.stat().st_size,digest,str(binary.relative_to(base.parent)),binary.stat().st_size,sha(binary)])
assert len(frozen)==30
table('public-providers.tsv',frozen)
print('PASS 29 ordered retained IU sources with exact Git blobs and object identities')
