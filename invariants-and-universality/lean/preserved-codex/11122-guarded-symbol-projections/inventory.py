"""Verify unchanged predecessors and bind the total Borel symbol projections."""
import csv, hashlib, os, re, shutil
from pathlib import Path
from check import flags

base = Path('original-workspace/thinning')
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

pins = {'manifest.tsv': '0c730bf6284204aa24585b00e884cd45ffdddbd6f95bccac98377955c141cb33', 'new.tsv': 'e8334af8bd46454c6c95b3a0904a2214a1cb56809c0af5dfac13655a7eddf87d', 'inputs.tsv': 'ff6df05cd827a0b5d46bb5aa52c7acc6552d8adb7f6cd9e32dd16469b41b1c01', 'order.txt': '6ea60380f93222e1250e8ac2d8354a3e0688a66cdc34986525e721495bdc8503', 'frozen.tsv': '328f57e857637b9192f9f550a6a0b266307e0e548cfc374e9208ba58b4687e87', 'axioms.receipt': '7cc5a9744ff12c375bfb5565dce392c3451cc31d78a9d80eb4b3d4832900cec2'}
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
assert (len(providers),len(prior))==(308,7)
assert sum(int(r['bytes']) for r in prior)==22427
assert prior[-1]['git_blob']=='be073fd9fa120a12b5fa0e9c860fbf1bf3e0a389'
public_pins={
  "IU11122CoordinateThinning": [
    "1f3b5922a98ff4b552102639df169d521d3bae38",
    "invariants-and-universality/lean/preserved-codex/11122-coordinate-thinning/src/IU11122CoordinateThinning.lean",
    "be073fd9fa120a12b5fa0e9c860fbf1bf3e0a389"
  ],
  "IU11122PatchRoster": [
    "1f3b5922a98ff4b552102639df169d521d3bae38",
    "invariants-and-universality/lean/preserved-codex/11122-coordinate-thinning/src/IU11122PatchRoster.lean",
    "c49280a4fa4803a32e91204355c9333e4a1e1d09"
  ],
  "IU11122ReciprocalCovers": [
    "1f3b5922a98ff4b552102639df169d521d3bae38",
    "invariants-and-universality/lean/preserved-codex/11122-coordinate-thinning/src/IU11122ReciprocalCovers.lean",
    "7a6d1f8c5d8b16494f2c8f19e9402a5949d78b88"
  ],
  "IU11122NullPatchUnion": [
    "1f3b5922a98ff4b552102639df169d521d3bae38",
    "invariants-and-universality/lean/preserved-codex/11122-coordinate-thinning/src/IU11122NullPatchUnion.lean",
    "027d421d4d2f581792291017b09303d272bacffc"
  ],
  "IU11122SymbolPatch": [
    "1f3b5922a98ff4b552102639df169d521d3bae38",
    "invariants-and-universality/lean/preserved-codex/11122-coordinate-thinning/src/IU11122SymbolPatch.lean",
    "3193d92fd1f30782b2b6a5cb447b8f9e661dbdcf"
  ],
  "IU11122OffAtomHull": [
    "1f3b5922a98ff4b552102639df169d521d3bae38",
    "invariants-and-universality/lean/preserved-codex/11122-coordinate-thinning/src/IU11122OffAtomHull.lean",
    "f30e8d55fbe9908f65302324d51cf0d59bb130e4"
  ],
  "IU11122PatchFormula": [
    "1f3b5922a98ff4b552102639df169d521d3bae38",
    "invariants-and-universality/lean/preserved-codex/11122-coordinate-thinning/src/IU11122PatchFormula.lean",
    "bd9ad89fa6f5bdbc846ada5c915ff3f1278644ac"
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
    role=r.get('role','CoordinateThinning')
    if n in public_pins:
        commit,path,blob=public_pins[n]
        assert blob==r['git_blob']
    else:
        commit,path=r['commit'],r['upstream']
    assert len(commit)==40 and path.startswith('invariants-and-universality/lean/') and Path(path).name==src.name
    inputs.append((role,r['order'],n,commit,path,src,*meta(src),obj,*meta(obj),ds))
modules=Path('modules.txt').read_text().splitlines()
assert len(modules)==len(set(modules))==6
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
    assert ds==(modules[i-1] if i else 'IU11122BinaryRays')
    for lineno,line in enumerate(data.decode().splitlines(),1):
        if line.startswith('theorem '):names.append((n,str(lineno),'IU11122.'+line.split()[1]))
    strict=(rc/(n+'-strict.receipt')).read_text()
    kernel=(rc/(n+'-kernel.receipt')).read_text()
    assert strict.startswith('command lean '+' '.join(flags)+' -R src -o '+str(obj)+' '+str(src)+' ')
    assert strict.endswith('input '+str(src)+' '+meta(src)[1]+'\nexit 0\noutput '+str(obj)+' '+meta(obj)[1]+'\n')
    assert kernel.startswith('command leanchecker -v '+n+' ') and kernel.endswith('input '+str(obj)+' '+meta(obj)[1]+'\nreplaying '+n+'\nexit 0\n')
    new.append((i+1,n,src,*meta(src),obj,*meta(obj),ds))
assert sum(int(r[3]) for r in new)==22415
assert new[-1][5]=='5269e1c1ecc8b5a06363366ac8841cf09a67544a'
seen=set()
def trace(n):
    if n in seen or n not in deps:return
    seen.add(n)
    for i in deps[n]:trace(i)
trace(modules[-1])
ordered=[n for n in deps if n in seen]
original=(base/rc/'order.txt').read_text().splitlines()
assert len(ordered)==261 and ordered==[n for n in original if n in seen]+modules
assert ordered[-7]=='IU11122BinaryRays'
assert not any(n in seen for n in public_pins)
assert all(int(r['reachable'])==1 for r in providers if r['module'] in seen)
for name,blob in [('IU11122SymbolChart','24aef924ee6f71277f331fed14a429352b8e409d'),
                  ('IU11122RealCoordinates','89770a8ef9ee81c223690cf5baf7801133de7dcc'),
                  ('IU11122InternalEvents','92b889f128201834680487c33090e1dfa9fa7fe7'),
                  ('IU11122BinaryRays','b1aa17853f8870267fa8d5248eefecb5fee821c2'),
                  ('Selection16410','b8d27baca7f118db132d000b28ce8841404b80cb')]:
    assert name in seen and any(r['module']==name and r['git_blob']==blob for r in providers)
(rc/'order.txt').write_text(''.join(n+'\n' for n in ordered))
tail='source bytes sha256 git_blob object object_bytes object_sha256 object_git_blob direct_imports'
emit('new.tsv','order module '+tail,new)
emit('inputs.tsv','role order module commit upstream '+tail+' reachable',[(*row,int(row[2] in seen)) for row in inputs])
exports=read(rc/'exports.tsv')
assert len(exports)==len(set(r['name'] for r in exports))==37
assert names==[(r['module'],r['line'],r['name']) for r in exports if r['kind']=='theorem']
from collections import Counter
assert Counter(r['kind'] for r in exports)=={'theorem':26,'def':6,'structure':1,'constructor':1,'projection':3}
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
for k in ['IU11122.SignedCut V z','IU11122.Slots V J Q B π ρ','IU11122.RealChart V d S α β E H',
          'IU11122.PairReader V S π ρ Y G M','V.mem dflt S','V.mem f K ↔ V.Map f S S','V.Map F V.omega K',
          'IU11121.Meas V.toSets S β S β (V.app F n)','IU11122.SymbolValues V S β Q π ρ H Y M dflt n (V.app F n)',
          'V.mem q u ↔ V.mem q Q ∧ V.mem (IU11122.addr V π ρ V.one n q) (V.app H x)',
          'IU11122.Observed V S β (IU11122.GoodSymbol V Q π ρ H n)',
          'IU11122.SignedCut V u → V.app f x = u','¬IU11122.SignedCut V u → V.app f x = dflt',
          'V.mem (V.app H x) Y → IU11122.GoodSymbol V Q π ρ H n x ∧ V.app f x = V.app (V.app M (V.app H x)) n',
          'IU11122.ZeroCut V dflt','IU11122.CodeFor V E H Y G M e l x → V.app f x = V.app l n',
          'V.mem i X → V.app (V.app F n) (V.app Z i) = V.app (V.app N i) n',
          'IU16410.ZFCModel.relate','IU16410.ZFCModel.select','IU16410.ZFCModel.map_space',
          'IU11122.obs_some','IU11122.obs_all','IU11122.real_coordinates','IU11122.chart_readback']:
    assert k in specific,k
for k in ['obs_signed_guard','projection_roster','symbol_projection_readback','symbol_projections','zero_symbol_projections','symbol_chart_projections']:
    assert "'IU11122."+k+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in specific
assert 'IU11122.coordinate_thinning' not in specific and 'BinaryPushforward' not in specific
expectedPath='original-workspace/symbols/obj:'+(base/rc/'lean-version.receipt').read_text().splitlines()[1].split(' ',1)[1]
assert os.environ['LEAN_PATH']==expectedPath
for p in rc.glob('*.receipt'):
    data=p.read_text()
    assert 'exit 0\n' in data and 'warning:' not in data and 'error:' not in data,p
    assert 'LEAN_PATH '+expectedPath+'\n' in data,p
files=[Path(k) for k in ('modules.txt','check.py','export.py','inventory.py','CROSSWALK.md')]
files+=sorted(p for d in ['src','obj','receipt'] for p in Path(d).iterdir() if p!=rc/'manifest.tsv')
emit('manifest.tsv',header,[(p,*meta(p)) for p in files])
print('files',len(files),'new sources',len(new),'bytes',sum(int(r[3]) for r in new),'inputs',len(inputs),'closure',len(ordered),'exports',len(exports))
