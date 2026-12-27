"""Verify unchanged predecessors and bind the checked point mass tier bound."""
import csv, hashlib, os, re, shutil
from pathlib import Path
from check import flags

base = Path('original-workspace/intervalprice')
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
 'manifest.tsv':'4542a0e0fc034e2299be6094d6484c5de6aeea29d57e88e85d691be0cbc8e023',
 'new.tsv':'06b7a705850ddddcf76519712e7b0ffe466e7a173fc3f45485bf157f47385e77',
 'inputs.tsv':'084e50f3fecbe76e36a751139c653906975b628d7c15679eef2841c9762a927c',
 'order.txt':'97f35f857e7c9af9dd4ebf48b44801c2dada67ba5ae0bbff7f63b08d34be19b0',
 'frozen.tsv':'82a13399407c8547c8626bb4faf0925731d45268ece55d5b1b61dcbe8bbfc977',
 'axioms.receipt':'290c593d198fe4c473e820499c140b169563c3b6818f7e28fea3d495a3bb5d4c'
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
assert (len(providers),len(prior))==(288,5)
assert sum(int(r['bytes']) for r in prior)==13866
assert prior[-1]['git_blob']=='f14b576836858a0011a1e6a336b14c5acdb16731'
public_pins={
  "IU11122IntervalOpenBounds": [
    "179189269f11872ee2a4d78753185b1c4b4c8157",
    "invariants-and-universality/lean/preserved-codex/11122-rational-half-open-interval-price/src/IU11122IntervalOpenBounds.lean",
    "4eeccbb5a4443e24d3b9c8f95d1eb6ee6a94ad72"
  ],
  "IU11122IntervalOpenCodes": [
    "179189269f11872ee2a4d78753185b1c4b4c8157",
    "invariants-and-universality/lean/preserved-codex/11122-rational-half-open-interval-price/src/IU11122IntervalOpenCodes.lean",
    "828865d5049109ed89135e3861b2ec337cad7d16"
  ],
  "IU11122IntervalSlack": [
    "179189269f11872ee2a4d78753185b1c4b4c8157",
    "invariants-and-universality/lean/preserved-codex/11122-rational-half-open-interval-price/src/IU11122IntervalSlack.lean",
    "c0d689fc481c8d3ccf6242be2c3bbeec67237497"
  ],
  "IU11122RationalIntervalPrice": [
    "179189269f11872ee2a4d78753185b1c4b4c8157",
    "invariants-and-universality/lean/preserved-codex/11122-rational-half-open-interval-price/src/IU11122RationalIntervalPrice.lean",
    "f14b576836858a0011a1e6a336b14c5acdb16731"
  ],
  "IU11122SingleOpenCharge": [
    "179189269f11872ee2a4d78753185b1c4b4c8157",
    "invariants-and-universality/lean/preserved-codex/11122-rational-half-open-interval-price/src/IU11122SingleOpenCharge.lean",
    "9c52a8dcadf42d95ccdbfd796f1c7138d955365e"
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
    role=r.get('role','RationalIntervalPrice')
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
    assert ds==(modules[i-1] if i else 'IU11122CoverUnions')
    for lineno,line in enumerate(data.decode().splitlines(),1):
        if line.startswith('theorem '):names.append((n,str(lineno),'IU11122.'+line.split()[1]))
    strict=(rc/(n+'-strict.receipt')).read_text()
    kernel=(rc/(n+'-kernel.receipt')).read_text()
    assert strict.startswith('command lean '+' '.join(flags)+' -R src -o '+str(obj)+' '+str(src)+' ')
    assert strict.endswith('input '+str(src)+' '+meta(src)[1]+'\nexit 0\noutput '+str(obj)+' '+meta(obj)[1]+'\n')
    assert kernel.startswith('command leanchecker -v '+n+' ') and kernel.endswith('input '+str(obj)+' '+meta(obj)[1]+'\nreplaying '+n+'\nexit 0\n')
    new.append((i+1,n,src,*meta(src),obj,*meta(obj),ds))
assert sum(int(r[3]) for r in new)==10712
assert new[-1][5]=='c2f04174e6e6d0867013443f5b2947d56edaf7b9'
seen=set()
def trace(n):
    if n in seen or n not in deps:return
    seen.add(n)
    for i in deps[n]:trace(i)
trace(modules[-1])
ordered=[n for n in deps if n in seen]
omitted=['IU11122OpenCoverLower']+[r['module'] for r in prior]
original=(base/rc/'order.txt').read_text().splitlines()
assert original[-len(omitted):]==omitted
assert len(ordered)==288 and ordered==original[:-len(omitted)]+modules
assert ordered[-5]=='IU11122CoverUnions'
assert [r['module'] for r in providers if int(r['reachable'])!=int(r['module'] in seen)]==omitted[:1]
assert seen.isdisjoint(omitted)
(rc/'order.txt').write_text(''.join(n+'\n' for n in ordered))
tail='source bytes sha256 git_blob object object_bytes object_sha256 object_git_blob direct_imports'
emit('new.tsv','order module '+tail,new)
emit('inputs.tsv','role order module commit upstream '+tail+' reachable',[(*row,int(row[2] in seen)) for row in inputs])
exports=read(rc/'exports.tsv')
assert len(exports)==len(set(r['name'] for r in exports))==9
assert names==[(r['module'],r['line'],r['name']) for r in exports if r['kind']=='theorem']
from collections import Counter
assert Counter(r['kind'] for r in exports)=={'theorem':8,'def':1}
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
          'IU11122.measurable_prefixes','IU11122.signed_singleton','IU11121.ProductSpace.Prefixes.apart',
          'IU11121.ProductSpace.num_card','IU16410.ZFCModel.below_cardinal',
          'V.mem z T ↔ V.mem z S ∧ V.mem (IU11121.ProductSpace.frac 1 m) (V.app η (V.singleton z))',
          'V.AtMost T m.val',
          "'IU11122.no_heavy_list' depends on axioms: [propext, Classical.choice, Quot.sound]",
          "'IU11122.point_atom_tier_bound' depends on axioms: [propext, Classical.choice, Quot.sound]"]:
    assert k in specific,k
assert 'BinaryPushforward' not in specific and 'RationalOpenPrices' not in specific
expectedPath='original-workspace/atomtier/obj:'+(base/rc/'lean-version.receipt').read_text().splitlines()[1].split(' ',1)[1]
assert os.environ['LEAN_PATH']==expectedPath
for p in rc.glob('*.receipt'):
    data=p.read_text()
    assert 'exit 0\n' in data and 'warning:' not in data and 'error:' not in data,p
    assert 'LEAN_PATH '+expectedPath+'\n' in data,p
files=[Path(k) for k in ('modules.txt','check.py','export.py','inventory.py','CROSSWALK.md')]
files+=sorted(p for d in ['src','obj','receipt'] for p in Path(d).iterdir() if p!=rc/'manifest.tsv')
emit('manifest.tsv',header,[(p,*meta(p)) for p in files])
print('files',len(files),'new sources',len(new),'bytes',sum(int(r[3]) for r in new),'inputs',len(inputs),'closure',len(ordered),'exports',len(exports))
