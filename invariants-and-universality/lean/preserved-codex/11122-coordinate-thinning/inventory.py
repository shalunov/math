"""Verify unchanged predecessors and bind the checked universal-null coordinate thinning."""
import csv, hashlib, os, re, shutil
from pathlib import Path
from check import flags

base = Path('original-workspace/residual')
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

pins = {'manifest.tsv': '9568cf09ae4e8ccb397f354c1654ae224d8090231a236726a85d892a2eb7309c', 'new.tsv': 'c613c92c6274a76277ce37b484123a075ec951d807535c175435619b832ae7ab', 'inputs.tsv': '26c01769dda3013159f0499b8f3565043b88ecefdc04d3ae043ce9452673ac11', 'order.txt': '858841d556f1ddc59ab69b0243b6fee62b3211636042252887eaee8d75109251', 'frozen.tsv': '7b5d89abb917ce25a52cee8b7c110f71dd772f67adace89b2d32c6e04601ff54', 'axioms.receipt': '037166bbf4226db74c7b9b3c8215a001c3e5fb704d4447016e040df61c7492c1'}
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
assert (len(providers),len(prior))==(300,8)
assert sum(int(r['bytes']) for r in prior)==29380
assert prior[-1]['git_blob']=='0a41e6f58c1c0a2f9c0bf17ff3ea65a9fae60fd1'
public_pins={
  "IU11122ResidualMeasure": [
    "b1d1d5ca2b1299b14a833c3990d6a50625b83e45",
    "invariants-and-universality/lean/preserved-codex/11122-normalized-atomless-restriction/src/IU11122ResidualMeasure.lean",
    "bdf855cf59950f35260087162e38bff6ccf4ca00"
  ],
  "IU11122DivisionAdd": [
    "b1d1d5ca2b1299b14a833c3990d6a50625b83e45",
    "invariants-and-universality/lean/preserved-codex/11122-normalized-atomless-restriction/src/IU11122DivisionAdd.lean",
    "c6fbc3b417825bd19812c849528e4daa6b9ae87c"
  ],
  "IU11122AtomEvents": [
    "b1d1d5ca2b1299b14a833c3990d6a50625b83e45",
    "invariants-and-universality/lean/preserved-codex/11122-normalized-atomless-restriction/src/IU11122AtomEvents.lean",
    "73b27013e231d6876047ba447d9abca4a1cb9668"
  ],
  "IU11122DivisionUnit": [
    "b1d1d5ca2b1299b14a833c3990d6a50625b83e45",
    "invariants-and-universality/lean/preserved-codex/11122-normalized-atomless-restriction/src/IU11122DivisionUnit.lean",
    "b7d9915e3abecedc29d64629d18289eb046ce8c7"
  ],
  "IU11122RatioDivision": [
    "b1d1d5ca2b1299b14a833c3990d6a50625b83e45",
    "invariants-and-universality/lean/preserved-codex/11122-normalized-atomless-restriction/src/IU11122RatioDivision.lean",
    "55ed472d6de06519df8ad875cf41b2833573caad"
  ],
  "IU11122DivisionCut": [
    "b1d1d5ca2b1299b14a833c3990d6a50625b83e45",
    "invariants-and-universality/lean/preserved-codex/11122-normalized-atomless-restriction/src/IU11122DivisionCut.lean",
    "dd09cf57f6a652d12f9f3e68126f16c2055ea910"
  ],
  "IU11122DivisionSummands": [
    "b1d1d5ca2b1299b14a833c3990d6a50625b83e45",
    "invariants-and-universality/lean/preserved-codex/11122-normalized-atomless-restriction/src/IU11122DivisionSummands.lean",
    "b7941b68435bb5715ef4ffb3c32e19ccea62c53a"
  ],
  "IU11122NormalizedRestriction": [
    "b1d1d5ca2b1299b14a833c3990d6a50625b83e45",
    "invariants-and-universality/lean/preserved-codex/11122-normalized-atomless-restriction/src/IU11122NormalizedRestriction.lean",
    "0a41e6f58c1c0a2f9c0bf17ff3ea65a9fae60fd1"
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
    role=r.get('role','NormalizedRestriction')
    if n in public_pins:
        commit,path,blob=public_pins[n]
        assert blob==r['git_blob']
    else:
        commit,path=r['commit'],r['upstream']
    assert len(commit)==40 and path.startswith('invariants-and-universality/lean/') and Path(path).name==src.name
    inputs.append((role,r['order'],n,commit,path,src,*meta(src),obj,*meta(obj),ds))
modules=Path('modules.txt').read_text().splitlines()
assert len(modules)==len(set(modules))==7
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
    assert ds==(modules[i-1] if i else 'IU11122NormalizedRestriction')
    for lineno,line in enumerate(data.decode().splitlines(),1):
        if line.startswith('theorem '):names.append((n,str(lineno),'IU11122.'+line.split()[1]))
    strict=(rc/(n+'-strict.receipt')).read_text()
    kernel=(rc/(n+'-kernel.receipt')).read_text()
    assert strict.startswith('command lean '+' '.join(flags)+' -R src -o '+str(obj)+' '+str(src)+' ')
    assert strict.endswith('input '+str(src)+' '+meta(src)[1]+'\nexit 0\noutput '+str(obj)+' '+meta(obj)[1]+'\n')
    assert kernel.startswith('command leanchecker -v '+n+' ') and kernel.endswith('input '+str(obj)+' '+meta(obj)[1]+'\nreplaying '+n+'\nexit 0\n')
    new.append((i+1,n,src,*meta(src),obj,*meta(obj),ds))
assert sum(int(r[3]) for r in new)==22427
assert new[-1][5]=='be073fd9fa120a12b5fa0e9c860fbf1bf3e0a389'
seen=set()
def trace(n):
    if n in seen or n not in deps:return
    seen.add(n)
    for i in deps[n]:trace(i)
trace(modules[-1])
ordered=[n for n in deps if n in seen]
original=(base/rc/'order.txt').read_text().splitlines()
assert len(ordered)==306 and ordered==original+modules
assert ordered[-8]=='IU11122NormalizedRestriction'
assert all(int(r['reachable'])==int(r['module'] in seen) for r in providers)
assert 'UnionBound16410' in seen
for name,blob in [('IU11122FactorMeasure','d908e6682eeba09fa7e43aa17f8cdfabdebab5d5'),('Selection16410','b8d27baca7f118db132d000b28ce8841404b80cb')]:
    assert name in seen and any(r['module']==name and r['git_blob']==blob for r in providers)
(rc/'order.txt').write_text(''.join(n+'\n' for n in ordered))
tail='source bytes sha256 git_blob object object_bytes object_sha256 object_git_blob direct_imports'
emit('new.tsv','order module '+tail,new)
emit('inputs.tsv','role order module commit upstream '+tail+' reachable',[(*row,int(row[2] in seen)) for row in inputs])
exports=read(rc/'exports.tsv')
assert len(exports)==len(set(r['name'] for r in exports))==31
assert names==[(r['module'],r['line'],r['name']) for r in exports if r['kind']=='theorem']
from collections import Counter
assert Counter(r['kind'] for r in exports)=={'theorem':19,'def':5,'structure':1,'constructor':1,'projection':5}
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
for k in ['IU11122.SignedCut V z','IU11122.Rays V S c','V.sub Z S','IU11122.UniversallyNullOn V S c Z',
          'IU11121.Atomless V.toSets S h','IU11121.Cut V.toSets ε → ε ≠ V.empty',
          'V.sub Z H ∧ IU11121.LT V.toSets (V.app h H) ε','V.atPair h H t','IU11121.ProductSpace.Low V one m q',
          'IU11121.Probability V.toSets X b μ','V.Map F V.omega K','IU11121.Meas V.toSets X b S c (V.app F n)',
          'IU16410.ZFCModel.relate','IU16410.ZFCModel.select','IU16410.ZFCModel.cover_bound',
          'IU11122.push_probability','IU11122.atomless_restriction','IU11122.PushLaw V X b μ c f η',
          'IU11121.Pre V.toSets X f H D','V.atPair μ e t ∧ t ≠ zero','V.atPair μ D zero',
          'V.mem z B ↔ V.mem z S ∧ V.app η (V.singleton z) ≠ V.empty',
          'V.Map E V.omega (V.power S)','V.Map D V.omega b',
          'IU11122.SymbolPatch V X b μ S c Z (V.app F n) (V.app E n) (V.app D n)',
          'IU11121.UnionSeq V.toSets E B','V.AtMost B V.omega','V.mem B c',
          'IU11121.UnionSeq V.toSets D H','V.mem H b','V.app μ H = V.empty',
          'V.mem z C ↔ V.mem z Z ∧ V.mem z B','V.sub C Z','V.AtMost C V.omega','V.mem C c',
          '¬V.mem x H','V.mem (V.app (V.app F n) x) Z ↔ V.mem (V.app (V.app F n) x) C']:
    assert k in specific,k
for k in ['universal_null_hull','off_atom_hull','symbol_patch_roster','null_patch_union','symbol_atom_union','coordinate_thinning']:
    assert "'IU11122."+k+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in specific
assert 'BinaryPushforward' not in specific and 'RationalOpenPrices' not in specific
expectedPath='original-workspace/thinning/obj:'+(base/rc/'lean-version.receipt').read_text().splitlines()[1].split(' ',1)[1]
assert os.environ['LEAN_PATH']==expectedPath
for p in rc.glob('*.receipt'):
    data=p.read_text()
    assert 'exit 0\n' in data and 'warning:' not in data and 'error:' not in data,p
    assert 'LEAN_PATH '+expectedPath+'\n' in data,p
files=[Path(k) for k in ('modules.txt','check.py','export.py','inventory.py','CROSSWALK.md')]
files+=sorted(p for d in ['src','obj','receipt'] for p in Path(d).iterdir() if p!=rc/'manifest.tsv')
emit('manifest.tsv',header,[(p,*meta(p)) for p in files])
print('files',len(files),'new sources',len(new),'bytes',sum(int(r[3]) for r in new),'inputs',len(inputs),'closure',len(ordered),'exports',len(exports))
