"""Validate the active inventory and the project against a recursive GitHub
Trees JSON response, the matching Lean and Lake sources and compiled imports.
Run in this directory, with the dependency path set and this delta compiled."""
import csv,hashlib,json,os,sys
from pathlib import Path as P
if not __debug__: raise ValueError('turn on assertions')
pin='313c1d2abf8faf08622c500104933b8306856687'
leanpin='eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
def blob(d):return hashlib.sha1(b'blob '+str(len(d)).encode()+b'\0'+d).hexdigest()
def sha(d):return hashlib.sha256(d).hexdigest()
def lines(p):return P(p).read_text().splitlines()
tree,lean,packs=map(P,sys.argv[1:4])
pub=list(map(P,sys.argv[4:]))
def provider(rel):
    return next(p/rel for p in roots if (p/rel).is_file())
t=json.loads(tree.read_text())
assert t['sha']==pin and t['truncated'] is False
blobs={x['path']:x['sha'] for x in t['tree'] if x['type']=='blob'}
roots=[P.cwd()]+list(map(P,os.environ['LEAN_PATH'].split(':')))
direct={n:imp.split() for n,imp in csv.reader(open('logs/inventory.tsv'),delimiter='\t')}
needed=set()
def visit(n):
    if n in needed:return
    for x in direct[n]:visit(x)
    needed.add(n)
visit('IU1772SignedPrefix')
assert needed==direct.keys()
proj={}
arch='a4d91b4d2843c70fe227a9f8b4309d282961f2e699e0e27e12197b3e5f2556ea'
base='IU1772AllStopped/'
preserved=set()
hist=P('predecessor.tsv').read_text().replace('\tIU1772AllStopped.zip\t'+arch+'\t'+base,'\tdelta\tthis-package\t')
assert sha(hist.encode())=='7ffeee1d567cb7c86eeeea3ae015b2a0e962aa0a8886be4c04823bca78cac2f6'
for z in csv.DictReader(open('predecessor.tsv'),delimiter='\t'):
    n,path=z['module'],z['path']
    assert z['imports'].split()==list(dict.fromkeys(direct[n])),n
    if path.startswith(base):
        assert z['revision']==arch and path==base+n+'.lean'
        preserved.add(n)
    elif path!='generated-by-flatten.py':
        assert blobs[path]==z['git_blob'],path
    proj[n]=(path,z['git_blob'],z['sha256'])
assert len(proj)==343 and len(preserved)==10
packages={p['name'].lower():p for p in json.load(open('lake-manifest.json'))['packages']}
assert packages['mathlib']['rev']=='56a005855ea17e0b0958f73ec801ae140b0a1679'
new=lines('order')
assert list(n for n in direct if n in new)==new
records=[]
seen=set()
for n,deps in direct.items():
    assert set(deps)<=seen,(n,set(deps)-seen)
    seen.add(n)
    group=n.split('.')[0].lower()
    file=n.replace('.','/')+'.lean'
    obj=provider(file[:-5]+'.olean')
    if n in new:
        assert obj.resolve()==(P.cwd()/(n+'.olean')).resolve()
        src=P(file)
        name,rev,path='delta','this-package',file
    elif n in proj:
        path,git,digest=proj[n]
        name,rev='shalunov/math',pin
        if n in preserved:
            name,rev='IU1772AllStopped.zip',arch
            src=provider(file)
            assert src.with_suffix('.olean').resolve()==obj.resolve()
        elif path=='generated-by-flatten.py':
            assert n in ['Mathlib.SetTheory.ZFC.Basic','Mathlib.SetTheory.ZFC.Rank']
            z=(packs/'mathlib'/file).read_text()
            body=z.replace('\nmodule\n','\n\n').replace('public import ','import ').replace('@[expose] public section','').replace('import Mathlib.SetTheory.ZFC.PSet\n','import ActualSecondSignedDTwo\n')
            assert sha(body.encode())==digest
            src=provider(file)
            assert src.with_suffix('.olean').resolve()==obj.resolve()
        else:
            src=next((r/path for r in pub if (r/path).is_file()),None)
            if src is None:src=provider(file)
        data=src.read_bytes()
        assert blob(data)==git and sha(data)==digest,n
        if n=='ActualSecondSignedDTwo':
            ps=(packs/'mathlib/Mathlib/SetTheory/ZFC/PSet.lean').read_bytes().splitlines(keepends=True)
            assert data.splitlines(keepends=True)[4785:5175]==ps[36:426]
    elif group in packages:
        pkg=packages[group]
        name,rev,path=pkg['url'],pkg['rev'],file
        src=packs/pkg['name']/file
    else:
        assert group in ['init','std','lean','lake'],n
        name,rev,path='leanprover/lean4',leanpin,('src/lake/' if group=='lake' else 'src/')+file
        src=lean/path.removeprefix("src/")
    d=src.read_bytes()
    records.append([n,name,rev,path,blob(d),sha(d),' '.join(dict.fromkeys(deps))])
header=['module','provider','revision','path','git_blob','sha256','imports']
def save(path,rows):
    s=''.join('\t'.join(r)+'\n' for r in [header]+rows)
    if P(path).exists():assert P(path).read_text()==s,path
    else:P(path).write_text(s)
save('closure.tsv',records)
save('nominal.tsv',[r for r in records if r[0] in proj or r[0] in new])
save('sources.tsv',[r for r in records if r[0] in new])
print('Public tree',pin,'entries',len(t['tree']),'not truncated')
print('PASS',len(records),'ordered reachable Lean sources, including',len(proj),'inherited nominal and',len(new),'new modules')
print('PASS public blob IDs and 10 preserved predecessor identities, staged Mathlib Basic and Rank regenerated in memory and matched, no other ZFC source chosen for those names')
print('PASS every new source SHA-256 and Git blob ID, direct edges, source and compiled object paths present')
