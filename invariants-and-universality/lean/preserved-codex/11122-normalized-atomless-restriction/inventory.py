"""Verify unchanged predecessors and bind the checked measurable restriction and positive normalization."""
import csv, hashlib, os, re, shutil
from pathlib import Path
from check import flags

base = Path('original-workspace/atomroster')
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

pins = {
 'manifest.tsv':'f97c1953ce21ef21875e434b7f36479dc7a5db81d31d845dcc522e849f8ea307',
 'new.tsv':'711f6a10613ca3e085f067fbf3e4e89138318514969c723ca8657add388c512e',
 'inputs.tsv':'15b38116740c3a7f885197f4aab461c42dfd1d033d2cd4fb53f997e9c936108d',
 'order.txt':'6d6ad17e4eeb35c23535727dc872f07b18e6379500c93f4ef22b7fc3a952bf45',
 'frozen.tsv':'24b0128ce789517781196dcc733f48ed3bcae23c9791a3d69e1705b7b09d8e2b',
 'axioms.receipt':'24449e049aba403bcd29d44924cd8ca9355db2b9a8826430f05e49fe49310c98'
}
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
assert (len(providers),len(prior))==(297,3)
assert sum(int(r['bytes']) for r in prior)==9894
assert prior[-1]['git_blob']=='859f4968944c9c7db84bd390a653dd3491713288'
public_pins={
  "IU11122PointTierGraph": [
    "767683409ca31790251085fee435ed1f439578a3",
    "invariants-and-universality/lean/preserved-codex/11122-countable-point-atoms/src/IU11122PointTierGraph.lean",
    "f97ae312b77f31441b5ffb847adb376457468243"
  ],
  "IU11122PointTierUnion": [
    "767683409ca31790251085fee435ed1f439578a3",
    "invariants-and-universality/lean/preserved-codex/11122-countable-point-atoms/src/IU11122PointTierUnion.lean",
    "703f33ac3644f7e17231cc1eb523b945607fc89d"
  ],
  "IU11122CountablePointAtoms": [
    "767683409ca31790251085fee435ed1f439578a3",
    "invariants-and-universality/lean/preserved-codex/11122-countable-point-atoms/src/IU11122CountablePointAtoms.lean",
    "859f4968944c9c7db84bd390a653dd3491713288"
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
    role=r.get('role','CountablePointAtoms')
    if n in public_pins:
        commit,path,blob=public_pins[n]
        assert blob==r['git_blob']
    else:
        commit,path=r['commit'],r['upstream']
    assert len(commit)==40 and path.startswith('invariants-and-universality/lean/') and Path(path).name==src.name
    inputs.append((role,r['order'],n,commit,path,src,*meta(src),obj,*meta(obj),ds))
modules=Path('modules.txt').read_text().splitlines()
assert len(modules)==len(set(modules))==8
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
    assert ds==(modules[i-1] if i else 'IU11122CountablePointAtoms')
    for lineno,line in enumerate(data.decode().splitlines(),1):
        if line.startswith('theorem '):names.append((n,str(lineno),'IU11122.'+line.split()[1]))
    strict=(rc/(n+'-strict.receipt')).read_text()
    kernel=(rc/(n+'-kernel.receipt')).read_text()
    assert strict.startswith('command lean '+' '.join(flags)+' -R src -o '+str(obj)+' '+str(src)+' ')
    assert strict.endswith('input '+str(src)+' '+meta(src)[1]+'\nexit 0\noutput '+str(obj)+' '+meta(obj)[1]+'\n')
    assert kernel.startswith('command leanchecker -v '+n+' ') and kernel.endswith('input '+str(obj)+' '+meta(obj)[1]+'\nreplaying '+n+'\nexit 0\n')
    new.append((i+1,n,src,*meta(src),obj,*meta(obj),ds))
assert sum(int(r[3]) for r in new)==29380
assert new[-1][5]=='0a41e6f58c1c0a2f9c0bf17ff3ea65a9fae60fd1'
seen=set()
def trace(n):
    if n in seen or n not in deps:return
    seen.add(n)
    for i in deps[n]:trace(i)
trace(modules[-1])
ordered=[n for n in deps if n in seen]
original=(base/rc/'order.txt').read_text().splitlines()
assert len(ordered)==299 and ordered==original+modules
assert ordered[-9]=='IU11122CountablePointAtoms'
assert all(int(r['reachable'])==int(r['module'] in seen) for r in providers)
assert 'UnionBound16410' in seen
(rc/'order.txt').write_text(''.join(n+'\n' for n in ordered))
tail='source bytes sha256 git_blob object object_bytes object_sha256 object_git_blob direct_imports'
emit('new.tsv','order module '+tail,new)
emit('inputs.tsv','role order module commit upstream '+tail+' reachable',[(*row,int(row[2] in seen)) for row in inputs])
exports=read(rc/'exports.tsv')
assert len(exports)==len(set(r['name'] for r in exports))==47
assert names==[(r['module'],r['line'],r['name']) for r in exports if r['kind']=='theorem']
from collections import Counter
assert Counter(r['kind'] for r in exports)=={'theorem':27,'def':3,'structure':1,'constructor':1,'projection':15}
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
for k in ['IU11122.SignedCut V z','IU11122.Rays V S c','IU11121.Probability V.toSets S c η',
          'IU11122.countable_point_atoms','IU11122.signed_singleton','IU16410.ZFCModel.onto_of_small',
          'IU11122.ResidualLaw V S c η B R g','V.mem z B ↔ V.mem z S ∧ V.app η (V.singleton z) ≠ V.empty',
          'V.AtMost B V.omega','V.mem B c','IU11121.Diff V.toSets S B R','V.mem R c','V.Map g c T',
          'IU11122.ResidualLaw.value','IU11122.ResidualLaw.add','IU11122.ResidualLaw.cont',
          'IU11121.Atomless V.toSets S g','V.app η R = V.empty ∧ ∀ (a : V.obj), V.mem a c → V.app g a = V.empty',
          'V.app η R ≠ V.empty','IU11121.Probability V.toSets S c h','IU11121.Atomless V.toSets S h',
          'IU11122.CutDivision V (V.app η R) (V.app g a) (V.app h a)',
          'V.app h a = V.empty ↔ V.app g a = V.empty','IU11122.RatioProduct V r s t',
          "'IU11122.residual_measure' depends on axioms: [propext, Classical.choice, Quot.sound]",
          "'IU11122.division_unit' depends on axioms: [propext, Classical.choice, Quot.sound]",
          "'IU11122.division_add' depends on axioms: [propext, Classical.choice, Quot.sound]",
          "'IU11122.positive_restriction' depends on axioms: [propext, Classical.choice, Quot.sound]",
          "'IU11122.atomless_restriction' depends on axioms: [propext, Classical.choice, Quot.sound]"]:
    assert k in specific,k
assert 'BinaryPushforward' not in specific and 'RationalOpenPrices' not in specific
expectedPath='original-workspace/residual/obj:'+(base/rc/'lean-version.receipt').read_text().splitlines()[1].split(' ',1)[1]
assert os.environ['LEAN_PATH']==expectedPath
for p in rc.glob('*.receipt'):
    data=p.read_text()
    assert 'exit 0\n' in data and 'warning:' not in data and 'error:' not in data,p
    assert 'LEAN_PATH '+expectedPath+'\n' in data,p
files=[Path(k) for k in ('modules.txt','check.py','export.py','inventory.py','CROSSWALK.md')]
files+=sorted(p for d in ['src','obj','receipt'] for p in Path(d).iterdir() if p!=rc/'manifest.tsv')
emit('manifest.tsv',header,[(p,*meta(p)) for p in files])
print('files',len(files),'new sources',len(new),'bytes',sum(int(r[3]) for r in new),'inputs',len(inputs),'closure',len(ordered),'exports',len(exports))
