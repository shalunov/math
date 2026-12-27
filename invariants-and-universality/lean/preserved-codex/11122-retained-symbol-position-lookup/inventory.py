"""Verify unchanged predecessors and bind the extension symbol lookup on the original generic coordinates."""
import csv, hashlib, os, re, shutil
from pathlib import Path
from check import flags

base = Path('original-workspace/indices')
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

pins = {'manifest.tsv': '1548b6ec8cbb088571e97f76f9aebc1e037a0773ba2ed73372d35b4072bef5db', 'new.tsv': '8cf36529d6575238fa63f347a5aaf092b36c9c317b513bcd071850261dca2abf', 'inputs.tsv': 'd8481d1c9216cc39f4a76126135f78933f55ea9a18cad54d782c68c131f36b0e', 'order.txt': '6e452fcb5a5006616be6a7e00689de87d0285b0873a747e501b3a276409cca9f', 'frozen.tsv': 'a2c8ba3419c7c7712a339d4c7c852fbada4a22f1ce15d1765c0736f925313d87', 'axioms.receipt': '1cc9c3a2d1847baaa393cd5ca62f4dd8ca37c0caa38e5458cd7338b0045e7ee3'}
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
assert (len(providers),len(prior))==(324,5)
assert sum(int(r['bytes']) for r in prior)==15805
assert prior[-1]['git_blob']=='1b43df6ccf2cc0b3f94abbb5d12ffbda4e1d1f35'
public_pins={
  "IU11122IndexRestriction": [
    "c31a459444ac85eb90971da6b979734642b48b7a",
    "invariants-and-universality/lean/preserved-codex/11122-ground-index-roster/src/IU11122IndexRestriction.lean",
    "58e755883f78164e53e7ad1aa74c74828e897ac8"
  ],
  "IU11122StoredIndices": [
    "c31a459444ac85eb90971da6b979734642b48b7a",
    "invariants-and-universality/lean/preserved-codex/11122-ground-index-roster/src/IU11122StoredIndices.lean",
    "1c3907ebccc89c876062328e91cf70d5ae156fd0"
  ],
  "IU11122RetainedRosters": [
    "c31a459444ac85eb90971da6b979734642b48b7a",
    "invariants-and-universality/lean/preserved-codex/11122-ground-index-roster/src/IU11122RetainedRosters.lean",
    "0e3e2bf82aa1b691091ff3a9227fe796b5708378"
  ],
  "IU11122CheckedIndices": [
    "c31a459444ac85eb90971da6b979734642b48b7a",
    "invariants-and-universality/lean/preserved-codex/11122-ground-index-roster/src/IU11122CheckedIndices.lean",
    "3591de51b8cebf8557eeb2f5b2c90c50d22bf648"
  ],
  "IU11122GroundIndexRoster": [
    "c31a459444ac85eb90971da6b979734642b48b7a",
    "invariants-and-universality/lean/preserved-codex/11122-ground-index-roster/src/IU11122GroundIndexRoster.lean",
    "1b43df6ccf2cc0b3f94abbb5d12ffbda4e1d1f35"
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
    role=r.get('role','GroundIndexRoster')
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
    assert ds==(modules[i-1] if i else 'IU11122GroundIndexRoster')
    for lineno,line in enumerate(data.decode().splitlines(),1):
        if line.startswith('theorem '):names.append((n,str(lineno),'IU11122.'+line.split()[1]))
    strict=(rc/(n+'-strict.receipt')).read_text()
    kernel=(rc/(n+'-kernel.receipt')).read_text()
    assert strict.startswith('command lean '+' '.join(flags)+' -R src -o '+str(obj)+' '+str(src)+' ')
    assert strict.endswith('input '+str(src)+' '+meta(src)[1]+'\nexit 0\noutput '+str(obj)+' '+meta(obj)[1]+'\n')
    assert kernel.startswith('command leanchecker -v '+n+' ') and kernel.endswith('input '+str(obj)+' '+meta(obj)[1]+'\nreplaying '+n+'\nexit 0\n')
    new.append((i+1,n,src,*meta(src),obj,*meta(obj),ds))
assert sum(int(r[3]) for r in new)==14387
assert new[-1][5]=='627a040c474da230b60fd90621e2eca672c23a39'
assert new[-2][5]=='d38cb79722f6a7488375add257ca080f2cb96e9b'
seen=set()
def trace(n):
    if n in seen or n not in deps:return
    seen.add(n)
    for i in deps[n]:trace(i)
trace(modules[-1])
ordered=[n for n in deps if n in seen]
original=(base/rc/'order.txt').read_text().splitlines()
assert len(ordered)==324 and ordered==original+modules
assert ordered[-5]=='IU11122GroundIndexRoster'
assert all(int(r['reachable'])==int(r['module'] in seen) for r in providers)
for name,blob in [('IU11122AtomEvents','73b27013e231d6876047ba447d9abca4a1cb9668'),
 ('IU11122CantorBorel','61e6fd24580efc6dff9cafda64d557639679bf16'),
 ('IU11122JointReadout','38f0bd06db351879e80f60e282b28c0b4063cd9e'),
 ('IU11122TotalReader','1e3fd551e96c2cd44aed2e9e974e616ebc035822'),
 ('IU11122SymbolRoster','1439190048830d2a7eaeae3ce4fa9a964e706ed8'),
 ('IU11122CheckedRoster','d1a3cb9fcbc31901ff90b4bfcbc68e54713f11bd'),
 ('IU11122BorelRays','3b6e2e2d7b06a56d50567c29fbee91c1a1ffa4a2'),
 ('IU11122CheckedSymbols','e878861906d0fe48c0e528a0f6f98f5648951810'),
 ('IU11122OldArithmetic','88a116b34896d4bc5a59d59ad0233eca8bc73b1d'),
 ('IU11121Rows','0c8ebdfeff7dd02bf37bdeea8df70c4a391a4bba'),
 ('IU11121Bits','09a8239f0eabdbe2271e2afed0618f02ed6a9e5e'),
 ('IU11121Carrier','18a2a62df6062a4002f3bca5060080740664e7d3'),
 ('Selection16410','b8d27baca7f118db132d000b28ce8841404b80cb')]:
    assert name in seen and any(r['module']==name and r['git_blob']==blob for r in providers)
(rc/'order.txt').write_text(''.join(n+'\n' for n in ordered))
tail='source bytes sha256 git_blob object object_bytes object_sha256 object_git_blob direct_imports'
emit('new.tsv','order module '+tail,new)
emit('inputs.tsv','role order module commit upstream '+tail+' reachable',[(*row,int(row[2] in seen)) for row in inputs])
exports=read(rc/'exports.tsv')
assert len(exports)==len(set(r['name'] for r in exports))==29
assert names==[(r['module'],r['line'],r['name']) for r in exports if r['kind']=='theorem']
from collections import Counter
assert Counter(r['kind'] for r in exports)=={'theorem':10,'def':2,'structure':2,'constructor':2,'projection':13}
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
for k in ['IU11122.IndexRestriction V k z C I C₀ f h',"IU11122.RetainedRosters V k S z W A N E' I C₀ h U D",
          'IU11122.NamedBits fair P gen array','IU11121.FairProduct V.toSets k j x b μ',
          'V.atPair h t i ∧ p = V.ordered i m ∧ V.atPair bits p one','V.Map T S (V.power V.omega)',
          'V.mem m (V.app T t) ↔ V.mem m V.omega ∧ V.mem t C₀ ∧ V.app bits (V.ordered (V.app h t) m) = V.one',
          'V.mem t S → ¬V.mem t C₀ → V.app T t = V.empty','V.sub B C₀ ∧ V.AtMost B V.omega ∧ V.mem B β',
          'IU11121.Meas V.toSets S β (V.power V.omega) γ T',
          'IU11122.NamedSymbolStrings.lookup : IU11122.RetainedBitMap (IU11121.Extension.extension P gen)',
          'IU11121.Extension.check P gen C₀','IU11121.Extension.check P gen h','IU11121.Extension.check P gen j',
          'IU11121.Extension.check P gen D','IU11122.ZeroCut (IU11121.Extension.extension P gen)',
          '∃ a ∈ G, IU11121.Forcing.BitEvent V.toSets x (V.ordered i m) V.one a',
          "∃ γ' out, IU11122.NamedSymbolStrings fair P gen z I C₀ h S' β' γ' array out",
          'IU16410.ZFCModel.relate','IU16410.ZFCModel.select','IU16410.ZFCModel.cut',
          'IU11122.check_product','IU11122.checked_index_data','IU11122.countable_signed_event',
          'IU11122.ray_meas','IU11122.signed_borel','IU11122.signedCut_check','IU11121.Extension.old_succ']:
    assert k in specific,k
for n,i,d in names:
    assert '#print axioms '+d+'\n' in (rc/'endpoint.stdin').read_text() and re.search(r'^@?'+re.escape(d)+r' : ∀',specific,re.M),d
expectedPath='original-workspace/retainedbits/obj:'+(base/rc/'lean-version.receipt').read_text().splitlines()[1].split(' ',1)[1]
assert os.environ['LEAN_PATH']==expectedPath
for p in rc.glob('*.receipt'):
    data=p.read_text()
    assert 'exit 0\n' in data and 'warning:' not in data and 'error:' not in data,p
    assert 'LEAN_PATH '+expectedPath+'\n' in data,p
files=[Path(k) for k in ('modules.txt','check.py','export.py','inventory.py','CROSSWALK.md')]
files+=sorted(p for d in ['src','obj','receipt'] for p in Path(d).iterdir() if p!=rc/'manifest.tsv')
emit('manifest.tsv',header,[(p,*meta(p)) for p in files])
print('files',len(files),'new sources',len(new),'bytes',sum(int(r[3]) for r in new),'inputs',len(inputs),'closure',len(ordered),'exports',len(exports))
