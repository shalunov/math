"""Verify unchanged predecessors and bind ground symbol thinning for a supplied agreement witness."""
import csv, hashlib, os, re, shutil
from pathlib import Path
from check import flags

base = Path('original-workspace/symbols')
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

pins = {'manifest.tsv': '7c1fc649e911debdf8ab90c0ab92f411eb6161c8cf62c7a8e01f0c80494f7f77', 'new.tsv': '1efc17ade4bfe86ac5cc54376533de450db40fc2d7d023c75d75fbb48d9e180f', 'inputs.tsv': 'f317895dd4697e870b9288b4b1bb8ddf7025eac5c35b27b4062faf62b7bdaddd', 'order.txt': '4abc69f2662dec6d8751515c7daca439fc51d43506adc0f010df26b2f1aed317', 'frozen.tsv': '53a4ad9dc11b25e474460e7bdfa4f25e116810ba0dea95b62c0ebe254d5e275b', 'axioms.receipt': '41c854566d971c3a9632e8fba8bc6a81f33234b3acba3ec65ef146bc563509c7'}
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
assert (len(providers),len(prior))==(315,6)
assert sum(int(r['bytes']) for r in prior)==22415
assert prior[-1]['git_blob']=='5269e1c1ecc8b5a06363366ac8841cf09a67544a'
public_pins={
  "IU11122SymbolGuard": [
    "96f40bf0474f9db341a576d6939d36a461b0c2d8",
    "invariants-and-universality/lean/preserved-codex/11122-guarded-symbol-projections/src/IU11122SymbolGuard.lean",
    "e960b3eeb4c4af790fa561ad2029b0344792df90"
  ],
  "IU11122SymbolRow": [
    "96f40bf0474f9db341a576d6939d36a461b0c2d8",
    "invariants-and-universality/lean/preserved-codex/11122-guarded-symbol-projections/src/IU11122SymbolRow.lean",
    "61dc2c22aa6e6906105c657f5bbcc44f3b0a2e3e"
  ],
  "IU11122SymbolOutput": [
    "96f40bf0474f9db341a576d6939d36a461b0c2d8",
    "invariants-and-universality/lean/preserved-codex/11122-guarded-symbol-projections/src/IU11122SymbolOutput.lean",
    "3ed79bf3fd535e4ed3977af6d61ea10e5ce5cb96"
  ],
  "IU11122SymbolRowEvents": [
    "96f40bf0474f9db341a576d6939d36a461b0c2d8",
    "invariants-and-universality/lean/preserved-codex/11122-guarded-symbol-projections/src/IU11122SymbolRowEvents.lean",
    "d8d256539c4e0638393ee93dcaaa16c0fba257ce"
  ],
  "IU11122ProjectionRoster": [
    "96f40bf0474f9db341a576d6939d36a461b0c2d8",
    "invariants-and-universality/lean/preserved-codex/11122-guarded-symbol-projections/src/IU11122ProjectionRoster.lean",
    "de1f51aec6cbe5575107499d572dee5be6731848"
  ],
  "IU11122SymbolProjections": [
    "96f40bf0474f9db341a576d6939d36a461b0c2d8",
    "invariants-and-universality/lean/preserved-codex/11122-guarded-symbol-projections/src/IU11122SymbolProjections.lean",
    "5269e1c1ecc8b5a06363366ac8841cf09a67544a"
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
    role=r.get('role','SymbolProjections')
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
    assert ds==(modules[i-1] if i else 'IU11122SymbolProjections,IU11122CoordinateThinning')
    for lineno,line in enumerate(data.decode().splitlines(),1):
        if line.startswith('theorem '):names.append((n,str(lineno),'IU11122.'+line.split()[1]))
    strict=(rc/(n+'-strict.receipt')).read_text()
    kernel=(rc/(n+'-kernel.receipt')).read_text()
    assert strict.startswith('command lean '+' '.join(flags)+' -R src -o '+str(obj)+' '+str(src)+' ')
    assert strict.endswith('input '+str(src)+' '+meta(src)[1]+'\nexit 0\noutput '+str(obj)+' '+meta(obj)[1]+'\n')
    assert kernel.startswith('command leanchecker -v '+n+' ') and kernel.endswith('input '+str(obj)+' '+meta(obj)[1]+'\nreplaying '+n+'\nexit 0\n')
    new.append((i+1,n,src,*meta(src),obj,*meta(obj),ds))
assert sum(int(r[3]) for r in new)==8748
assert new[-1][5]=='1979ce1f5ee04a952b431e4c0cf21687825bbf5c'
seen=set()
def trace(n):
    if n in seen or n not in deps:return
    seen.add(n)
    for i in deps[n]:trace(i)
trace(modules[-1])
ordered=[n for n in deps if n in seen]
original=(base/rc/'order.txt').read_text().splitlines()
thin=Path('original-workspace/thinning/receipt/order.txt')
assert meta(thin)[1]=='6ea60380f93222e1250e8ac2d8354a3e0688a66cdc34986525e721495bdc8503'
thin_order=thin.read_text().splitlines()
assert len(ordered)==315 and ordered==thin_order+[r['module'] for r in prior]+modules
assert [n for n in ordered if n in original]==original
assert all(n in seen for n in public_pins)
for name,blob in [('IU11122SymbolChart','24aef924ee6f71277f331fed14a429352b8e409d'),
                  ('IU11122ImageBorel','d85d95905f4b36c4b3f1ef58ed0395a6ded55f1d'),
                  ('IU11122CoordinateThinning','be073fd9fa120a12b5fa0e9c860fbf1bf3e0a389'),
                  ('IU11122NullPatchUnion','027d421d4d2f581792291017b09303d272bacffc'),
                  ('IU11122CoverUnions','6fbca311359e80e422361bedc26c88d933bd6fcc'),
                  ('Selection16410','b8d27baca7f118db132d000b28ce8841404b80cb')]:
    assert name in seen and any(r['module']==name and r['git_blob']==blob for r in providers)
(rc/'order.txt').write_text(''.join(n+'\n' for n in ordered))
tail='source bytes sha256 git_blob object object_bytes object_sha256 object_git_blob direct_imports'
emit('new.tsv','order module '+tail,new)
emit('inputs.tsv','role order module commit upstream '+tail+' reachable',[(*row,int(row[2] in seen)) for row in inputs])
exports=read(rc/'exports.tsv')
assert len(exports)==len(set(r['name'] for r in exports))==16
assert names==[(r['module'],r['line'],r['name']) for r in exports if r['kind']=='theorem']
from collections import Counter
assert Counter(r['kind'] for r in exports)=={'theorem':7,'def':2,'structure':1,'constructor':1,'projection':5}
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
for k in ['IU11122.SymbolChart V k S z X J W A π Q B ρ N O K d α β I R',
          'IU11122.PairReader V S π ρ Y G M','IU11121.Probability V.toSets X b μ',
          'IU11121.Meas V.toSets X b S β g','V.sub E X','V.mem x E → V.app g x = V.app K x',
          'V.sub Z S','IU11122.UniversallyNullOn V S β Z','V.mem (V.app (V.app N x) n) Z',
          'IU11122.AgreedSymbols V X b S β Q π ρ R Y M N K g E L F','V.mem f L ↔ V.Map f X S',
          'V.Map F V.omega L','IU11121.Meas V.toSets X b S β (V.app F n)','IU11122.ZeroCut V dflt',
          'V.app (V.app P n) (V.app K x) = V.app (V.app N x) n',
          'V.app (V.app F n) x = V.app (V.app P n) (V.app g x)',
          'V.app (V.app F n) x = V.app (V.app N x) n',
          'V.mem H b','V.app μ H = V.empty',"IU11121.Diff V.toSets E H E'","V.sub E' E",
          'V.sub C Z','V.AtMost C V.omega','V.mem C β',"V.mem x E' →",'V.mem (V.app (V.app N x) n) C',
          '¬∃ U, V.mem U b ∧ V.app μ U = V.empty ∧ V.sub E U',
          "IU11122.NoNullHull V b μ E → IU11122.NoNullHull V b μ E'",
          'IU16410.ZFCModel.relate','IU16410.ZFCModel.select','IU16410.ZFCModel.map_space',
          'IU11122.compose_internal','IU11122.symbol_chart_projections','IU11122.coordinate_thinning',
          'IU11122.prefix_event_pair','IU11122.null_patch_step']:
    assert k in specific,k
for k in ['compose_symbol_roster','agreed_symbol_roster','lift_ground_hull','no_hull_after_patch','ground_symbol_thinning']:
    assert "'IU11122."+k+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in specific
assert "'IU11122.symbol_composition_meas' does not depend on any axioms" in specific
expectedPath='original-workspace/groundjoin/obj:'+(base/rc/'lean-version.receipt').read_text().splitlines()[1].split(' ',1)[1]
assert os.environ['LEAN_PATH']==expectedPath
for p in rc.glob('*.receipt'):
    data=p.read_text()
    assert 'exit 0\n' in data and 'warning:' not in data and 'error:' not in data,p
    assert 'LEAN_PATH '+expectedPath+'\n' in data,p
files=[Path(k) for k in ('modules.txt','check.py','export.py','inventory.py','CROSSWALK.md')]
files+=sorted(p for d in ['src','obj','receipt'] for p in Path(d).iterdir() if p!=rc/'manifest.tsv')
emit('manifest.tsv',header,[(p,*meta(p)) for p in files])
print('files',len(files),'new sources',len(new),'bytes',sum(int(r[3]) for r in new),'inputs',len(inputs),'closure',len(ordered),'exports',len(exports))
