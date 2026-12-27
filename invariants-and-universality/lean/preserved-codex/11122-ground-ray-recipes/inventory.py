"""Verify unchanged predecessors and bind the ground rational-ray recipe constructor."""
import csv, hashlib, os, re, shutil
from pathlib import Path
from check import flags

base = Path('original-workspace/depthtwo')
stock = Path('original-workspace/reader/receipt')
rc = Path('receipt')
def meta(p):
    p=Path(p)
    assert p.is_file() and not p.is_symlink(),p
    data=p.read_bytes()
    n=str(len(data))
    return n,hashlib.sha256(data).hexdigest(),hashlib.sha1(b'blob '+n.encode()+b'\0'+data).hexdigest()
def saved(r,key=''):
    return tuple(r[key+k] for k in ['bytes','sha256','git_blob'])
def read(path):
    with path.open() as f:
        return list(csv.DictReader(f,delimiter='\t'))
def emit(path,cols,rows):
    with (rc/path).open('w') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n')
        w.writerow(cols.split())
        w.writerows(rows)

pins = {'manifest.tsv': 'b2362670132157349dc9d8d814d29a3e3e17c4f6ad90342ffbe5a050f5a5f802', 'new.tsv': '82c33344e3e8bd7801308f3f40202bc116d4cb0257dc11f67101cf59276a119e', 'inputs.tsv': '943b34c5dc1a4d529aa00556d55650366b0e26926e5d2ae15b55c38aeaa0d8ae', 'order.txt': 'fcb7d78485fa981ae816a387552128de5d3746b5b0de403cff6dcc9f97bbfb20', 'frozen.tsv': 'ffca4cdc1acfdd71f27014de634aa0c032c58fff1c89882197dac35901c6d300', 'axioms.receipt': '8d4d29dcb73fa11d193c8db7fed1e2f8b6a81d9a9194b8827a9f642fd99e9bfe'}
for p,h in pins.items():assert meta(base/rc/p)[1]==h,p
for ix in ['manifest.tsv','frozen.tsv']:
    for r in read(base/rc/ix):assert meta(base/r['file'])==saved(r),r['file']
frozen=[Path(r['file']) for r in read(base/rc/'frozen.tsv')]+[base/rc/p for p in pins]
assert meta(stock/'stock.tsv')[1]=='2632f19f5370c5ac12b46a4b1749674e4f8d30db0ed13f5b9a23d155fc4d1637'
assert meta(stock/'mathlib.receipt')[1]=='47c448bab5595e0742a81603f790b07110bb47ddfd5341878abedd5961eb063b'
for r in read(stock/'stock.tsv'):
    assert shutil.which(Path(r['binary']).name)==r['binary'] and meta(r['binary'])==saved(r)
math=Path('original-workspace/claim/math')
mathlib=(stock/'mathlib.receipt').read_text()
assert ('mathlib4 56a005855ea17e0b0958f73ec801ae140b0a1679 ' in mathlib and
        meta(math/'lake-manifest.json')[1] in mathlib and (math/'lean-toolchain').read_text().strip() in mathlib)
assert 'Lean (version 4.35.0' in (rc/'lean-version.receipt').read_text()
header='file bytes sha256 git_blob'
emit('frozen.tsv',header,[(p,*meta(p)) for p in frozen])
emit('stock.tsv',header,[(p,*meta(p)) for p in [*[Path(r['binary']) for r in read(stock/'stock.tsv')],
     stock/'stock.tsv',stock/'mathlib.receipt',math/'lake-manifest.json',math/'lean-toolchain']])
(rc/'mathlib.txt').write_text(mathlib)

providers=read(base/rc/'inputs.tsv')
prior=read(base/rc/'new.tsv')
assert (len(providers),len(prior))==(337,5)
assert sum(int(r['bytes']) for r in prior)==19635
assert prior[-1]['git_blob']=='aa70bfd0855835bb0ab164a4c6393639ec6574bb'
public_pins={
  "IU11122RecipeEvaluator": [
    "c6ff05a2f29e6f85bf09bec9d4ceab90073312e9",
    "invariants-and-universality/lean/preserved-codex/11122-closed-union-trace/src/IU11122RecipeEvaluator.lean",
    "fb32e835f2ef335de11c7fb3eeaac59206fbc53f"
  ],
  "IU11122RationalLayers": [
    "c6ff05a2f29e6f85bf09bec9d4ceab90073312e9",
    "invariants-and-universality/lean/preserved-codex/11122-closed-union-trace/src/IU11122RationalLayers.lean",
    "5c8a440ea197d17efeb4cd320d7f3b5d12f6e25a"
  ],
  "IU11122RecipeRosterCheck": [
    "c6ff05a2f29e6f85bf09bec9d4ceab90073312e9",
    "invariants-and-universality/lean/preserved-codex/11122-closed-union-trace/src/IU11122RecipeRosterCheck.lean",
    "eed1f9009694a31ae8cfa50d9161c201e8824282"
  ],
  "IU11122RationalLayerTrace": [
    "c6ff05a2f29e6f85bf09bec9d4ceab90073312e9",
    "invariants-and-universality/lean/preserved-codex/11122-closed-union-trace/src/IU11122RationalLayerTrace.lean",
    "ac034a6b049390ff04a7445fff9047be9122e19b"
  ],
  "IU11122ClosedUnionTrace": [
    "c6ff05a2f29e6f85bf09bec9d4ceab90073312e9",
    "invariants-and-universality/lean/preserved-codex/11122-closed-union-trace/src/IU11122ClosedUnionTrace.lean",
    "aa70bfd0855835bb0ab164a4c6393639ec6574bb"
  ]
}
assert set(public_pins)=={r['module'] for r in prior}
deps={}
def imports(n,p):
    ds=re.findall(r'^(?:(?:public|meta|private) )*import (?:all )?([.\w]+)',p.read_text(),re.M)
    assert n not in deps and all(i in deps or i.startswith('Mathlib.') for i in ds),n
    deps[n]=ds
    return ','.join(ds)
inputs=[]
for r in providers+prior:
    n=r['module']
    src=base/r['source']
    obj=base/r['object']
    assert (src.name,obj.name)==(n+'.lean',n+'.olean')
    assert meta(src)==saved(r) and meta(obj)==saved(r,'object_')
    ds=imports(n,src)
    assert ds==r['direct_imports']
    role=r.get('role','ClosedUnionTrace')
    if n in public_pins:
        commit,path,blob=public_pins[n]
        assert blob==r['git_blob']
    else:
        commit,path=r['commit'],r['upstream']
    assert len(commit)==40 and path.startswith('invariants-and-universality/lean/') and Path(path).name==src.name
    inputs.append((role,r['order'],n,commit,path,src,*meta(src),obj,*meta(obj),ds))
modules=Path('modules.txt').read_text().splitlines()
assert len(modules)==len(set(modules))==4
assert {p.stem for p in Path('src').glob('*.lean')}=={p.stem for p in Path('obj').glob('*.olean')}==set(modules)
new=[]
names=[]
for i,n in enumerate(modules):
    src=Path('src',n+'.lean')
    obj=Path('obj',n+'.olean')
    data=src.read_bytes()
    assert data.endswith(b'\n') and b'\r' not in data
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|opaque|sorryAx|implemented_by|native_decide)\b',data.decode())
    ds=imports(n,src)
    assert ds==(modules[i-1] if i else 'IU11122ClosedUnionTrace')
    for lineno,line in enumerate(data.decode().splitlines(),1):
        if line.startswith('theorem '):names.append((n,str(lineno),'IU11122.'+line.split()[1]))
    strict=(rc/(n+'-strict.receipt')).read_text()
    kernel=(rc/(n+'-kernel.receipt')).read_text()
    assert strict.startswith('command lean '+' '.join(flags)+' -R src -o '+str(obj)+' '+str(src)+' ')
    assert strict.endswith('input '+str(src)+' '+meta(src)[1]+'\nexit 0\noutput '+str(obj)+' '+meta(obj)[1]+'\n')
    assert kernel.startswith('command leanchecker -v '+n+' ') and kernel.endswith('input '+str(obj)+' '+meta(obj)[1]+'\nreplaying '+n+'\nexit 0\n')
    new.append((i+1,n,src,*meta(src),obj,*meta(obj),ds))
assert sum(int(r[3]) for r in new)==14599
assert new[-1][5]=='2f7efa94643ae9d071341eb3eade005eb30d8573'
assert new[-1][4]=='e8717e558f95f683c5575b1baf7387b83e4e8f32148705de48de96b8b65b998f'
seen=set()
def trace(n):
    if n in seen or n not in deps:return
    seen.add(n)
    for i in deps[n]:trace(i)
trace(modules[-1])
ordered=[n for n in deps if n in seen]
original=(base/rc/'order.txt').read_text().splitlines()
assert len(ordered)==337 and ordered==original+modules
assert ordered[-5]=='IU11122ClosedUnionTrace'
assert all(int(r['reachable'])==int(r['module'] in seen) for r in providers)
for name,blob in [('IU11122OpenCatalog','dae07560d6ebef7dfe49869d5fc2d29957d53a95'),
 ('IU11122OpenDecoder','69df8ce7374dcc320e5a5742777f112678642337'),
 ('IU11122RationalOpenTrace','8bbc8d589184170b517137f67183f2f910665923'),
 ('IU11122OpenRecipeRun','c3d0c24280004c17d97a55a0d9198a4dc7e5f4ad'),
 ('IU11122BorelRays','3b6e2e2d7b06a56d50567c29fbee91c1a1ffa4a2'),
 ('IU11122SignedGraph','43b970796ed588fc21ea491bd68ec80b83e24089'),
 ('IU11122CountableAlphabet','526eb02cfbf8850277c1e4d3d6cfc57f7bc1c5ab'),
 ('IU11122InternalEvents','92b889f128201834680487c33090e1dfa9fa7fe7'),
 ('IU11122ImageBorel','d85d95905f4b36c4b3f1ef58ed0395a6ded55f1d'),
 ('CountableFamilies16410','4b7fdcc1b4a7e440c9f61b8c5fc490446cda159d'),
 ('IU11121Generated','fc1502a8da0e2a4d06f6b62ffd97881d20dd43f1'),
 ('IU11121Preimages','fcef9496ae2b60da56f337771a4694ff72af4a34'),
 ('IU11121Language','f45a52f9f6c2ff7a157cbc0d93289c3f3def2371'),
 ('IU11121Carrier','18a2a62df6062a4002f3bca5060080740664e7d3'),
 ('ContinuumSize16410','1658fe8b67f82397e5c65a9a5a64d8e51a6338e4'),
 ('Selection16410','b8d27baca7f118db132d000b28ce8841404b80cb')]:
    assert name in seen and any(r['module']==name and r['git_blob']==blob for r in providers)
(rc/'order.txt').write_text(''.join(n+'\n' for n in ordered))
tail='source bytes sha256 git_blob object object_bytes object_sha256 object_git_blob direct_imports'
emit('new.tsv','order module '+tail,new)
emit('inputs.tsv','role order module commit upstream '+tail+' reachable',[(*row,int(row[2] in seen)) for row in inputs])
exports=read(rc/'exports.tsv')
assert len(exports)==len(set(r['name'] for r in exports))==39
assert names==[(r['module'],r['line'],r['name']) for r in exports if r['kind']=='theorem']
from collections import Counter
assert Counter(r['kind'] for r in exports)=={'theorem':15,'def':5,'structure':1,'constructor':1,'projection':17}
for typ in ['heads','axioms','endpoint']:
    inp=rc/(typ+'.stdin')
    output=(rc/(typ+'.receipt')).read_text()
    assert all(k in output for k in [*flags,meta(inp)[1],new[-1][8]]) and output.endswith('exit 0\n')
    for r in exports:
        d=r['name']
        ax=[] if r['axioms']=='-' else r['axioms'].split(',')
        assert set(ax)<={'propext','Classical.choice','Quot.sound'}
        if typ=='axioms' or '#print axioms '+d+'\n' in inp.read_text():
            assert '#print axioms '+d+'\n' in inp.read_text()
            assert "'"+d+"' "+('depends on axioms: ['+', '.join(ax)+']' if ax else 'does not depend on any axioms') in output.splitlines()
        if typ=='heads' and r['kind'] in ['theorem','structure','def']:
            assert d in output
            line=Path('src/'+r['module']+'.lean').read_text().splitlines()[int(r['line'])-1]
            assert line.startswith(r['kind']+' '+d.removeprefix('IU11122.'))
specific=(rc/'endpoint.receipt').read_text()
assert '?m.' not in specific
assert 'IU11121.Extension.' not in specific
for k in ['IU11122.OpenBook V X b K H','V.Map e V.omega K','V.Onto e V.omega K',
          'V.mem p R ↔ V.Map p V.omega K','IU11122.RecipeEvaluator V X b K H R t',
          'V.atPair g y u ∧ V.mem q u','V.atPair e n i ∧ V.atPair p n a',
          'V.Map A Q R','V.Map B Q b','V.app B q = V.app t (V.app A q)',
          'IU11122.OpenRecipeRun V X b K H (V.app A q) L (V.app B q)',
          'V.mem x (V.app B q) ↔ V.mem x X ∧ V.mem q (V.app g x)',
          'V.mem x (V.app B q) ↔ IU11122.SignedCut V x ∧ V.mem q (V.app g x)',
          'IU11122.GroundRayRecipes.padding','IU11122.GroundRayRecipes.repeated',
          'IU11122.GroundRayRecipes.emptyRay','IU11121.Meas V.toSets X b S c g',
          'V.Map g X S →','IU11122.LocalRayBasis V X Q g → ∃ K H e R A t B',
          'IU11122.signed_enumeration','IU11122.pair_count','IU16410.ZFCModel.onto_of_small',
          'IU16410.ZFCModel.relate','IU16410.ZFCModel.select','IU11122.meas_signed',
          'IU11122.dOpenTest','IU11122.dLessQ','IU11122.compose_internal']:
    assert k in specific,k
for n,i,d in names:
    assert '#print axioms '+d+'\n' in (rc/'endpoint.stdin').read_text() and re.search(r'^@?'+re.escape(d)+r' : ∀',specific,re.M),d
expectedPath='original-workspace/rayrecipes/obj:'+(base/rc/'lean-version.receipt').read_text().splitlines()[1].split(' ',1)[1]
assert os.environ['LEAN_PATH']==expectedPath
for p in rc.glob('*.receipt'):
    data=p.read_text()
    assert 'exit 0\n' in data and 'warning:' not in data and 'error:' not in data,p
    assert 'LEAN_PATH '+expectedPath+'\n' in data,p
files=[Path(k) for k in ('modules.txt','check.py','export.py','inventory.py','CROSSWALK.md')]
files+=sorted(p for d in ['src','obj','receipt'] for p in Path(d).iterdir() if p!=rc/'manifest.tsv')
emit('manifest.tsv',header,[(p,*meta(p)) for p in files])
print('files',len(files),'new sources',len(new),'bytes',sum(int(r[3]) for r in new),'inputs',len(inputs),'closure',len(ordered),'exports',len(exports))
