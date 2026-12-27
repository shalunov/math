"""Verify unchanged predecessors and bind the checked point atom roster and countability result."""
import csv, hashlib, os, re, shutil
from pathlib import Path
from check import flags

base = Path('original-workspace/atomtier')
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
 'manifest.tsv':'9bb46e18d2f22f7e1698c4cd47767d8db64f2b7f50f4ad345304bd7b582656f4',
 'new.tsv':'b25209180bb2125f9da3ed199f6f45421549f1ee5291b2c76a1d3b1f83397d4d',
 'inputs.tsv':'f6236fb45590f7d88c38e826c8882f0112e2a01a1d580d077d43d2e4e8b864de',
 'order.txt':'d53ea0f39110e6c1cbdc324924b4a0de55b12ba6c4d2b39d1b1a703e46c9728d',
 'frozen.tsv':'a01f0b1f9bc56587a13efbf700edf19f00ac3010e04c34e99e884d0c4e4d06fc',
 'axioms.receipt':'5658dc1709fd274a60e7a793b52a98b01c2f4c04083ace98438aad3cf3d39b4a'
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
assert (len(providers),len(prior))==(293,4)
assert sum(int(r['bytes']) for r in prior)==10712
assert prior[-1]['git_blob']=='c2f04174e6e6d0867013443f5b2947d56edaf7b9'
public_pins={
  "IU11122AtomTierPrefixes": [
    "6ee19e07a634d016a806a59912d47d22b32bd4d8",
    "invariants-and-universality/lean/preserved-codex/11122-single-point-atom-tier/src/IU11122AtomTierPrefixes.lean",
    "817e91385bd7f1927b38a883cc0ed464781c7f13"
  ],
  "IU11122AtomTierRoster": [
    "6ee19e07a634d016a806a59912d47d22b32bd4d8",
    "invariants-and-universality/lean/preserved-codex/11122-single-point-atom-tier/src/IU11122AtomTierRoster.lean",
    "0be0cd7e509a896e9d94ab7858d2a1b70d4a29bf"
  ],
  "IU11122AtomTierWeights": [
    "6ee19e07a634d016a806a59912d47d22b32bd4d8",
    "invariants-and-universality/lean/preserved-codex/11122-single-point-atom-tier/src/IU11122AtomTierWeights.lean",
    "f32561e5367e542e3ee9d24d1d57811a794e8671"
  ],
  "IU11122PointAtomTier": [
    "6ee19e07a634d016a806a59912d47d22b32bd4d8",
    "invariants-and-universality/lean/preserved-codex/11122-single-point-atom-tier/src/IU11122PointAtomTier.lean",
    "c2f04174e6e6d0867013443f5b2947d56edaf7b9"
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
    role=r.get('role','PointAtomTier')
    if n in public_pins:
        commit,path,blob=public_pins[n]
        assert blob==r['git_blob']
    else:
        commit,path=r['commit'],r['upstream']
    assert len(commit)==40 and path.startswith('invariants-and-universality/lean/') and Path(path).name==src.name
    inputs.append((role,r['order'],n,commit,path,src,*meta(src),obj,*meta(obj),ds))
modules=Path('modules.txt').read_text().splitlines()
assert len(modules)==len(set(modules))==3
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
    assert ds==(modules[i-1] if i else 'IU11122PointAtomTier')
    for lineno,line in enumerate(data.decode().splitlines(),1):
        if line.startswith('theorem '):names.append((n,str(lineno),'IU11122.'+line.split()[1]))
    strict=(rc/(n+'-strict.receipt')).read_text()
    kernel=(rc/(n+'-kernel.receipt')).read_text()
    assert strict.startswith('command lean '+' '.join(flags)+' -R src -o '+str(obj)+' '+str(src)+' ')
    assert strict.endswith('input '+str(src)+' '+meta(src)[1]+'\nexit 0\noutput '+str(obj)+' '+meta(obj)[1]+'\n')
    assert kernel.startswith('command leanchecker -v '+n+' ') and kernel.endswith('input '+str(obj)+' '+meta(obj)[1]+'\nreplaying '+n+'\nexit 0\n')
    new.append((i+1,n,src,*meta(src),obj,*meta(obj),ds))
assert sum(int(r[3]) for r in new)==9894
assert new[-1][5]=='859f4968944c9c7db84bd390a653dd3491713288'
seen=set()
def trace(n):
    if n in seen or n not in deps:return
    seen.add(n)
    for i in deps[n]:trace(i)
trace(modules[-1])
ordered=[n for n in deps if n in seen]
original=(base/rc/'order.txt').read_text().splitlines()
assert len(ordered)==291 and ordered==original+modules
assert ordered[-4]=='IU11122PointAtomTier'
assert all(int(r['reachable'])==int(r['module'] in seen) for r in providers)
assert 'UnionBound16410' in seen
(rc/'order.txt').write_text(''.join(n+'\n' for n in ordered))
tail='source bytes sha256 git_blob object object_bytes object_sha256 object_git_blob direct_imports'
emit('new.tsv','order module '+tail,new)
emit('inputs.tsv','role order module commit upstream '+tail+' reachable',[(*row,int(row[2] in seen)) for row in inputs])
exports=read(rc/'exports.tsv')
assert len(exports)==len(set(r['name'] for r in exports))==10
assert names==[(r['module'],r['line'],r['name']) for r in exports if r['kind']=='theorem']
from collections import Counter
assert Counter(r['kind'] for r in exports)=={'theorem':9,'def':1}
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
          'IU11122.point_atom_tier_bound','IU11122.signed_singleton','IU11122.PointTierRow',
          'IU16410.ZFCModel.cover_bound','V.Map F V.omega (V.power S)','V.app F V.empty = V.empty',
          'V.mem z (V.app F m.val) ↔','V.mem z S ∧ V.mem (IU11121.ProductSpace.frac 1 m) (V.app η (V.singleton z))',
          'V.AtMost (V.app F n) n','V.mem z B ↔ V.mem z S ∧ V.app η (V.singleton z) ≠ V.empty',
          'V.mem z B ↔ ∃ n, V.mem n V.omega ∧ V.mem z (V.app F n)','V.AtMost B V.omega',
          "'IU11122.point_tier_countable' depends on axioms: [propext, Classical.choice, Quot.sound]",
          "'IU11122.countable_point_atoms' depends on axioms: [propext, Classical.choice, Quot.sound]"]:
    assert k in specific,k
assert 'BinaryPushforward' not in specific and 'RationalOpenPrices' not in specific
expectedPath='original-workspace/atomroster/obj:'+(base/rc/'lean-version.receipt').read_text().splitlines()[1].split(' ',1)[1]
assert os.environ['LEAN_PATH']==expectedPath
for p in rc.glob('*.receipt'):
    data=p.read_text()
    assert 'exit 0\n' in data and 'warning:' not in data and 'error:' not in data,p
    assert 'LEAN_PATH '+expectedPath+'\n' in data,p
files=[Path(k) for k in ('modules.txt','check.py','export.py','inventory.py','CROSSWALK.md')]
files+=sorted(p for d in ['src','obj','receipt'] for p in Path(d).iterdir() if p!=rc/'manifest.tsv')
emit('manifest.tsv',header,[(p,*meta(p)) for p in files])
print('files',len(files),'new sources',len(new),'bytes',sum(int(r[3]) for r in new),'inputs',len(inputs),'closure',len(ordered),'exports',len(exports))
