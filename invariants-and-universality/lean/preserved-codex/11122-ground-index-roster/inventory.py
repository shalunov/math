"""Verify unchanged predecessors and bind the checked original index restriction and roster."""
import csv, hashlib, os, re, shutil
from pathlib import Path
from check import flags

base = Path('original-workspace/groundjoin')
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

pins = {'manifest.tsv': 'c935fe936e1a72830e154ee32e26d629cd78b9c56ae17d470ba8d671f8e6cbcb', 'new.tsv': '9c96c93f727a97b6b0cd05cab642644daee0e8e56d4e1d8f106af6d4485ccbc7', 'inputs.tsv': '68932a77f23abf5b7c29e8cc6e32ac4751310d7507885295b05debc39da2de64', 'order.txt': '93dc5d9e43b3bded2c16f9f0ae5185197ccca03331b41226c28da1e60baec71e', 'frozen.tsv': '5fcf4c689aa42e49e76fe32ebe989383068aee0963b3beb41a69e90279901949', 'axioms.receipt': 'c34524277789b767401b722eaae86507ec941fdd860f0233ba90ed7ab6b46200'}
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
assert (len(providers),len(prior))==(321,3)
assert sum(int(r['bytes']) for r in prior)==8748
assert prior[-1]['git_blob']=='1979ce1f5ee04a952b431e4c0cf21687825bbf5c'
public_pins={
  "IU11122GroundSymbolThinning": [
    "85e673446efa57f10e9585cabdf0b39ddbc78429",
    "invariants-and-universality/lean/preserved-codex/11122-ground-symbol-thinning/src/IU11122GroundSymbolThinning.lean",
    "1979ce1f5ee04a952b431e4c0cf21687825bbf5c"
  ],
  "IU11122SymbolComposition": [
    "85e673446efa57f10e9585cabdf0b39ddbc78429",
    "invariants-and-universality/lean/preserved-codex/11122-ground-symbol-thinning/src/IU11122SymbolComposition.lean",
    "5e0bb363ca1f3632cf40be8970659154db48767a"
  ],
  "IU11122AgreedSymbols": [
    "85e673446efa57f10e9585cabdf0b39ddbc78429",
    "invariants-and-universality/lean/preserved-codex/11122-ground-symbol-thinning/src/IU11122AgreedSymbols.lean",
    "d526da94da193ff80f5de2ec614c6e44f2170cac"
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
    role=r.get('role','GroundSymbolThinning')
    if n in public_pins:
        commit,path,blob=public_pins[n]
        assert blob==r['git_blob']
    else:
        commit,path=r['commit'],r['upstream']
    assert len(commit)==40 and path.startswith('invariants-and-universality/lean/') and Path(path).name==src.name
    inputs.append((role,r['order'],n,commit,path,src,*meta(src),obj,*meta(obj),ds))
modules=Path('modules.txt').read_text().splitlines()
assert len(modules)==len(set(modules))==5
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
    assert ds==(modules[i-1] if i else 'IU11122GroundSymbolThinning')
    for lineno,line in enumerate(data.decode().splitlines(),1):
        if line.startswith('theorem '):names.append((n,str(lineno),'IU11122.'+line.split()[1]))
    strict=(rc/(n+'-strict.receipt')).read_text()
    kernel=(rc/(n+'-kernel.receipt')).read_text()
    assert strict.startswith('command lean '+' '.join(flags)+' -R src -o '+str(obj)+' '+str(src)+' ')
    assert strict.endswith('input '+str(src)+' '+meta(src)[1]+'\nexit 0\noutput '+str(obj)+' '+meta(obj)[1]+'\n')
    assert kernel.startswith('command leanchecker -v '+n+' ') and kernel.endswith('input '+str(obj)+' '+meta(obj)[1]+'\nreplaying '+n+'\nexit 0\n')
    new.append((i+1,n,src,*meta(src),obj,*meta(obj),ds))
assert sum(int(r[3]) for r in new)==15805
assert new[-1][5]=='1b43df6ccf2cc0b3f94abbb5d12ffbda4e1d1f35'
seen=set()
def trace(n):
    if n in seen or n not in deps:return
    seen.add(n)
    for i in deps[n]:trace(i)
trace(modules[-1])
ordered=[n for n in deps if n in seen]
original=(base/rc/'order.txt').read_text().splitlines()
assert len(ordered)==320 and ordered==original+modules
assert ordered[-6]=='IU11122GroundSymbolThinning'
assert all(int(r['reachable'])==int(r['module'] in seen) for r in providers)
for name,blob in [('IU11122SymbolChart','24aef924ee6f71277f331fed14a429352b8e409d'),
 ('IU11122SymbolRoster','1439190048830d2a7eaeae3ce4fa9a964e706ed8'),
 ('IU11122CodeFamily','b45e1136e2e55e59aca3132ce0ba4bd8023c3412'),
 ('IU11122Roster','5740246f36da888905414a1a0de990e3573c5924'),
 ('IU11122CheckedSymbols','e878861906d0fe48c0e528a0f6f98f5648951810'),
 ('IU11122OldArithmetic','88a116b34896d4bc5a59d59ad0233eca8bc73b1d'),
 ('Selection16410','b8d27baca7f118db132d000b28ce8841404b80cb')]:
    assert name in seen and any(r['module']==name and r['git_blob']==blob for r in providers)
(rc/'order.txt').write_text(''.join(n+'\n' for n in ordered))
tail='source bytes sha256 git_blob object object_bytes object_sha256 object_git_blob direct_imports'
emit('new.tsv','order module '+tail,new)
emit('inputs.tsv','role order module commit upstream '+tail+' reachable',[(*row,int(row[2] in seen)) for row in inputs])
exports=read(rc/'exports.tsv')
assert len(exports)==len(set(r['name'] for r in exports))==40
assert names==[(r['module'],r['line'],r['name']) for r in exports if r['kind']=='theorem']
from collections import Counter
assert Counter(r['kind'] for r in exports)=={'theorem':11,'def':4,'structure':2,'constructor':2,'projection':21}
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
for k in ['IU11122.SymbolChart V k S z X J W A π Q B ρ N O K d α β e R',
          'IU11122.CodeMap V k X J L T W P A','IU11122.PairReader V S π ρ Y G M','IU11121.Probability V.toSets X b μ',
          'IU11121.Meas V.toSets X b S β g','V.sub E X','V.mem x E → V.app g x = V.app K x',
          'V.sub Z S','IU11122.UniversallyNullOn V S β Z','V.mem (V.app (V.app N x) n) Z',
          'V.mem H b','V.app μ H = V.empty',"IU11121.Diff V.toSets E H E'","V.sub E' E",
          'V.sub C Z','V.AtMost C V.omega','V.mem C β',"V.mem x E' →",'V.mem (V.app (V.app N x) n) C',
          "IU11122.NoNullHull V b μ E → IU11122.NoNullHull V b μ E'",
          'IU16410.ZFCModel.relate','IU16410.ZFCModel.select','IU16410.ZFCModel.map_space',
          'IU16410.ZFCModel.inverse','IU11122.original_roster','IU11122.ground_symbol_thinning',
          'V.mem i I ↔ V.mem i k ∧ ∃ y, V.atPair z i y ∧ V.mem y C',
          'V.mem y C₀ ↔ V.mem y C ∧ ∃ i, V.mem i k ∧ V.atPair z i y',
          'V.atPair f i y ↔ V.mem i I ∧ V.atPair z i y','V.AtMost I V.omega','V.Map h C₀ I',
          'V.app h (V.app (V.app N x) n) = V.app l n','V.Map l V.omega I',
          "V.Map D E' U",'IU11122.StoredIndices V k S z W A N x (V.app D x)',
          'V.app W x = V.ordered a (V.ordered m r) → l = m',
          "k ≠ V.empty → I = V.empty → E' = V.empty",'IU11122.ZeroCut V (V.app (V.app N x) n)',
          'IU11121.Extension.check pres gen H','IU11121.Extension.check pres gen D',
          'IU11122.IndexRestriction V k z C I C₀ f h',"IU11122.RetainedRosters V k S z W A N E' I C₀ h U D"]:
    assert k in specific,k
for k in ['restrict_symbol_indices','restrict_stored_indices','retained_rosters','checked_index_data','checked_retained_sets','ground_index_roster']:
    assert "'IU11122."+k+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in specific
expectedPath='original-workspace/indices/obj:'+(base/rc/'lean-version.receipt').read_text().splitlines()[1].split(' ',1)[1]
assert os.environ['LEAN_PATH']==expectedPath
for p in rc.glob('*.receipt'):
    data=p.read_text()
    assert 'exit 0\n' in data and 'warning:' not in data and 'error:' not in data,p
    assert 'LEAN_PATH '+expectedPath+'\n' in data,p
files=[Path(k) for k in ('modules.txt','check.py','export.py','inventory.py','CROSSWALK.md')]
files+=sorted(p for d in ['src','obj','receipt'] for p in Path(d).iterdir() if p!=rc/'manifest.tsv')
emit('manifest.tsv',header,[(p,*meta(p)) for p in files])
print('files',len(files),'new sources',len(new),'bytes',sum(int(r[3]) for r in new),'inputs',len(inputs),'closure',len(ordered),'exports',len(exports))
