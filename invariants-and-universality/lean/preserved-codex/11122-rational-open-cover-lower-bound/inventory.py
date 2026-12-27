"""Verify unchanged predecessors and bind the checked probability lower bound for rational open-cover prices."""
import csv, hashlib, os, re, shutil
from pathlib import Path
from check import flags

base = Path('original-workspace/openprice')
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
 'manifest.tsv':'6e7bf35f3a602618f343c418f3cff2a1c0facce2caf75dbd45322b9fa4f79a51',
 'new.tsv':'d53b2972d1f02b9e488b33d03f2570b87b4f900ce84f254569e469daeb730529',
 'inputs.tsv':'54185e3ce22c90fada52fb57d81532955c27d0d5205a083e648ae6b6fe06ca0c',
 'order.txt':'9f94a57587fa2bbb52e0d4095e496ea39ff7d1d82e6c3269097ad834adc89d64',
 'frozen.tsv':'e8c23d826897fa1a012238ced220a5eba887359863ab00b28f00fbf0556f09a2',
 'axioms.receipt':'bd7894668641c5aa1bf5063316e3344d3b375c3e88287774c2f1e7fe02734f50'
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
assert (len(providers),len(prior))==(278,8)
assert sum(int(r['bytes']) for r in prior)==31790
assert prior[-1]['git_blob']=='6a5631119b86c04017e2c5f2383dc9fb2d7ec2fe'
public_pins={
  "IU11122DyadicInterpolation": [
    "b61923a9ea2439d79a1954e0e388b37694007628",
    "invariants-and-universality/lean/preserved-codex/11122-rational-interval-pushforward/src/IU11122DyadicInterpolation.lean",
    "efb63841b81758833b752511d49ca956c7ae72c9"
  ],
  "IU11122RationalInterval": [
    "b61923a9ea2439d79a1954e0e388b37694007628",
    "invariants-and-universality/lean/preserved-codex/11122-rational-interval-pushforward/src/IU11122RationalInterval.lean",
    "11761429f7fcf55c05f0edeccf14dad9a9dc56ca"
  ],
  "IU11122RationalPushforward": [
    "b61923a9ea2439d79a1954e0e388b37694007628",
    "invariants-and-universality/lean/preserved-codex/11122-rational-interval-pushforward/src/IU11122RationalPushforward.lean",
    "f4849e42dd41ffe3c623fdb8646674f4ba9cf1c6"
  ],
  "IU11122RationalRayMass": [
    "b61923a9ea2439d79a1954e0e388b37694007628",
    "invariants-and-universality/lean/preserved-codex/11122-rational-interval-pushforward/src/IU11122RationalRayMass.lean",
    "66910c831c61cb4def1b79dc9a572240d4483c20"
  ],
  "IU11122ChargeGuards": [
    "d1bcd2cfe349c638cb6708fbb4958cd7e76aa408",
    "invariants-and-universality/lean/preserved-codex/11122-rational-open-cover-cost/src/IU11122ChargeGuards.lean",
    "0bf0123c3adeba983eaab3f86d4e32e8f3b4ce9c"
  ],
  "IU11122OpenCatalog": [
    "d1bcd2cfe349c638cb6708fbb4958cd7e76aa408",
    "invariants-and-universality/lean/preserved-codex/11122-rational-open-cover-cost/src/IU11122OpenCatalog.lean",
    "dae07560d6ebef7dfe49869d5fc2d29957d53a95"
  ],
  "IU11122OpenDecoder": [
    "d1bcd2cfe349c638cb6708fbb4958cd7e76aa408",
    "invariants-and-universality/lean/preserved-codex/11122-rational-open-cover-cost/src/IU11122OpenDecoder.lean",
    "69df8ce7374dcc320e5a5742777f112678642337"
  ],
  "IU11122OpenPadding": [
    "d1bcd2cfe349c638cb6708fbb4958cd7e76aa408",
    "invariants-and-universality/lean/preserved-codex/11122-rational-open-cover-cost/src/IU11122OpenPadding.lean",
    "7d53e25418cae5eee5e872a8ff3e384e88a4b05c"
  ],
  "IU11122OpenUnitSegment": [
    "d1bcd2cfe349c638cb6708fbb4958cd7e76aa408",
    "invariants-and-universality/lean/preserved-codex/11122-rational-open-cover-cost/src/IU11122OpenUnitSegment.lean",
    "7bd5b5359cc694f52ac029561f3e432e626cc8f7"
  ],
  "IU11122PrefixCharges": [
    "d1bcd2cfe349c638cb6708fbb4958cd7e76aa408",
    "invariants-and-universality/lean/preserved-codex/11122-rational-open-cover-cost/src/IU11122PrefixCharges.lean",
    "12dbfa1cca6e56b08f37c5c82bf3b0345f7896cf"
  ],
  "IU11122PriceFormula": [
    "d1bcd2cfe349c638cb6708fbb4958cd7e76aa408",
    "invariants-and-universality/lean/preserved-codex/11122-rational-open-cover-cost/src/IU11122PriceFormula.lean",
    "ffc7b5e225522af2bfd22bcfa206962fc1484dd2"
  ],
  "IU11122RationalCoverCost": [
    "d1bcd2cfe349c638cb6708fbb4958cd7e76aa408",
    "invariants-and-universality/lean/preserved-codex/11122-rational-open-cover-cost/src/IU11122RationalCoverCost.lean",
    "6a5631119b86c04017e2c5f2383dc9fb2d7ec2fe"
  ]
}
assert set(public_pins)=={r['module'] for r in providers[-4:]+prior}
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
    role=r.get('role','RationalCoverCost')
    if n in public_pins:
        commit,path,blob=public_pins[n]
        assert blob==r['git_blob']
    else:
        commit,path=r['commit'],r['upstream']
    assert len(commit)==40 and path.startswith('invariants-and-universality/lean/') and Path(path).name==src.name
    inputs.append((role,r['order'],n,commit,path,src,*meta(src),obj,*meta(obj),ds))
modules=Path('modules.txt').read_text().splitlines()
assert len(modules)==len(set(modules))==2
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
    assert ds==(modules[i-1] if i else 'IU11122RationalCoverCost,IU11121DisjointParts')
    for lineno,line in enumerate(data.decode().splitlines(),1):
        if line.startswith('theorem '):names.append((n,str(lineno),'IU11122.'+line.split()[1]))
    strict=(rc/(n+'-strict.receipt')).read_text()
    kernel=(rc/(n+'-kernel.receipt')).read_text()
    assert strict.startswith('command lean '+' '.join(flags)+' -R src -o '+str(obj)+' '+str(src)+' ')
    assert strict.endswith('input '+str(src)+' '+meta(src)[1]+'\nexit 0\noutput '+str(obj)+' '+meta(obj)[1]+'\n')
    assert kernel.startswith('command leanchecker -v '+n+' ') and kernel.endswith('input '+str(obj)+' '+meta(obj)[1]+'\nreplaying '+n+'\nexit 0\n')
    new.append((i+1,n,src,*meta(src),obj,*meta(obj),ds))
assert sum(int(r[3]) for r in new)==7763
assert new[-1][5]=='2e63d9867a5adc22e3dc5c607e6bdb4cbe9caf13'
seen=set()
def trace(n):
    if n in seen or n not in deps:return
    seen.add(n)
    for i in deps[n]:trace(i)
trace(modules[-1])
ordered=[n for n in deps if n in seen]
added=['IU11121DisjointParts']
assert len(ordered)==285 and [n for n in ordered if n not in added]==(base/rc/'order.txt').read_text().splitlines()+modules
assert [r['module'] for r in providers if int(r['reachable'])!=int(r['module'] in seen)]==added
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
for k in ['IU11122.BinaryPushforward V j x b μ d S c F ν','IU11122.probability_le_open_cover_cost',
          'IU11122.open_cover_reaches','IU11122.RationalOpenPrices V x b μ S c F ν U K H T G',
          'V.sub (V.app ν A) (V.app G A)','IU11122.PriceTest','IU11121.ProductSpace.Totals',
          'IU11122.OpenCover V K H c A p E','IU11121.ProductSpace.Prefixes V c E f',
          'V.mem r (V.app ν A) → ∃ n, V.mem n V.omega ∧ V.mem r (V.app s n)',
          "'IU11122.probability_le_open_cover_cost' depends on axioms: [propext, Classical.choice, Quot.sound]"]:
    assert k in specific,k
expectedPath='original-workspace/coverlower/obj:'+(base/rc/'lean-version.receipt').read_text().splitlines()[1].split(' ',1)[1]
assert os.environ['LEAN_PATH']==expectedPath
for p in rc.glob('*.receipt'):
    data=p.read_text()
    assert 'exit 0\n' in data and 'warning:' not in data and 'error:' not in data,p
    assert 'LEAN_PATH '+expectedPath+'\n' in data,p
files=[Path(k) for k in ('modules.txt','check.py','export.py','inventory.py','CROSSWALK.md')]
files+=sorted(p for d in ['src','obj','receipt'] for p in Path(d).iterdir() if p!=rc/'manifest.tsv')
emit('manifest.tsv',header,[(p,*meta(p)) for p in files])
print('files',len(files),'new sources',len(new),'bytes',sum(int(r[3]) for r in new),'inputs',len(inputs),'closure',len(ordered),'exports',len(exports))
