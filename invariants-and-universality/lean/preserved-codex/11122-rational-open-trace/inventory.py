"""Verify unchanged predecessors and bind the old-point trace of rational-open recipes."""
import csv, hashlib, os, re, shutil
from pathlib import Path
from check import flags

base = Path('original-workspace/retainedbits')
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

pins = {'manifest.tsv': 'bc2c6051d5501fbe9261120fdc533383721dde344af8946093a4bffa4281f250', 'new.tsv': '4fd65a7976322cd0731666c8e707fa631892a4dab423951b0381725d4bfc5645', 'inputs.tsv': '90caf1cb41974158e280aff4224de2c482727a1419276c42a37c1f93a26cf7a3', 'order.txt': '7bebad07d3e8b7219992a90c1b65a3a00467a943646af14924f46d10a28bada9', 'frozen.tsv': '02865b0d20a0023f51cf8b0449bbb8a131d3466d9c5493b1775452ed4e16ded7', 'axioms.receipt': '617570f0fbae4ac92834d242bcd477f87fb97e5b17e940b0ddf447a0caf6abe9'}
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
assert (len(providers),len(prior))==(329,4)
assert sum(int(r['bytes']) for r in prior)==14387
assert prior[-1]['git_blob']=='627a040c474da230b60fd90621e2eca672c23a39'
assert prior[-2]['git_blob']=='d38cb79722f6a7488375add257ca080f2cb96e9b'
public_pins={
  "IU11122RetainedBitGraph": [
    "292f928f20093eb5ca3bfe32515597ecd2d189cc",
    "invariants-and-universality/lean/preserved-codex/11122-retained-symbol-position-lookup/src/IU11122RetainedBitGraph.lean",
    "ab7b32d5a3e66fd2112809ff1298a00a7fbc6ed5"
  ],
  "IU11122RetainedBitBorel": [
    "292f928f20093eb5ca3bfe32515597ecd2d189cc",
    "invariants-and-universality/lean/preserved-codex/11122-retained-symbol-position-lookup/src/IU11122RetainedBitBorel.lean",
    "407aebe1f253da485c116ac7a3960b7c270d9688"
  ],
  "IU11122NamedSymbolStrings": [
    "292f928f20093eb5ca3bfe32515597ecd2d189cc",
    "invariants-and-universality/lean/preserved-codex/11122-retained-symbol-position-lookup/src/IU11122NamedSymbolStrings.lean",
    "d38cb79722f6a7488375add257ca080f2cb96e9b"
  ],
  "IU11122RetainedPositionLookup": [
    "292f928f20093eb5ca3bfe32515597ecd2d189cc",
    "invariants-and-universality/lean/preserved-codex/11122-retained-symbol-position-lookup/src/IU11122RetainedPositionLookup.lean",
    "627a040c474da230b60fd90621e2eca672c23a39"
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
    role=r.get('role','RetainedSymbolPositionLookup')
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
    assert ds==(modules[i-1] if i else 'IU11122RetainedPositionLookup')
    for lineno,line in enumerate(data.decode().splitlines(),1):
        if line.startswith('theorem '):names.append((n,str(lineno),'IU11122.'+line.split()[1]))
    strict=(rc/(n+'-strict.receipt')).read_text()
    kernel=(rc/(n+'-kernel.receipt')).read_text()
    assert strict.startswith('command lean '+' '.join(flags)+' -R src -o '+str(obj)+' '+str(src)+' ')
    assert strict.endswith('input '+str(src)+' '+meta(src)[1]+'\nexit 0\noutput '+str(obj)+' '+meta(obj)[1]+'\n')
    assert kernel.startswith('command leanchecker -v '+n+' ') and kernel.endswith('input '+str(obj)+' '+meta(obj)[1]+'\nreplaying '+n+'\nexit 0\n')
    new.append((i+1,n,src,*meta(src),obj,*meta(obj),ds))
assert sum(int(r[3]) for r in new)==13575
assert new[-1][5]=='8bbc8d589184170b517137f67183f2f910665923'
seen=set()
def trace(n):
    if n in seen or n not in deps:return
    seen.add(n)
    for i in deps[n]:trace(i)
trace(modules[-1])
ordered=[n for n in deps if n in seen]
original=(base/rc/'order.txt').read_text().splitlines()
assert len(ordered)==328 and ordered==original+modules
assert ordered[-5]=='IU11122RetainedPositionLookup'
assert all(int(r['reachable'])==int(r['module'] in seen) for r in providers)
for name,blob in [('IU11122OpenCatalog','dae07560d6ebef7dfe49869d5fc2d29957d53a95'),
 ('IU11122OpenDecoder','69df8ce7374dcc320e5a5742777f112678642337'),
 ('IU11122BinaryRays','b1aa17853f8870267fa8d5248eefecb5fee821c2'),
 ('IU11122SignedTransport','15b0e3f1661057e93dc3ae8b6bf8e52733198caa'),
 ('IU11122FunctionValues','f76af5bfc199d1771491ff3c7f8945f43d48e0a7'),
 ('IU11122CheckedSymbols','e878861906d0fe48c0e528a0f6f98f5648951810'),
 ('IU11122OldArithmetic','88a116b34896d4bc5a59d59ad0233eca8bc73b1d'),
 ('IU11121Preimages','fcef9496ae2b60da56f337771a4694ff72af4a34'),
 ('IU11121Language','f45a52f9f6c2ff7a157cbc0d93289c3f3def2371'),
 ('IU11121Carrier','18a2a62df6062a4002f3bca5060080740664e7d3')]:
    assert name in seen and any(r['module']==name and r['git_blob']==blob for r in providers)
(rc/'order.txt').write_text(''.join(n+'\n' for n in ordered))
tail='source bytes sha256 git_blob object object_bytes object_sha256 object_git_blob direct_imports'
emit('new.tsv','order module '+tail,new)
emit('inputs.tsv','role order module commit upstream '+tail+' reachable',[(*row,int(row[2] in seen)) for row in inputs])
exports=read(rc/'exports.tsv')
assert len(exports)==len(set(r['name'] for r in exports))==38
assert names==[(r['module'],r['line'],r['name']) for r in exports if r['kind']=='theorem']
from collections import Counter
assert Counter(r['kind'] for r in exports)=={'theorem':17,'structure':2,'constructor':2,'projection':17}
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
assert not re.search(r'Extension.check P gen (H|L|U)\b',specific)
for k in ['IU11122.OpenBook V S c K H',"IU11122.OpenBook (IU11121.Extension.extension P gen) S' c' K' H'",
          'IU11122.OpenRecipeRun.events : IU11122.EventList V K H c p L',
          'IU11122.OpenRecipeRun.measured : V.mem U c',
          'IU11122.OpenRecipeRun.union : IU11121.UnionSeq V.toSets L U',
          'V.mem x S ∧ ∃ n l r, V.mem n V.omega ∧ V.app p n = IU11122.openPair V l r ∧ IU11122.OpenTest V l r x',
          '∃ s, IU11122.LessQ V s r ∧ ¬V.mem s x',
          "IU11122.OpenRecipeTrace.catalog : IU11121.Extension.check P gen K = K'",
          'IU11122.OpenRecipeTrace.allIndices','IU11122.OpenRecipeTrace.position',
          "IU11122.OpenRecipeTrace.fresh : IU11122.OpenRecipeRun (IU11121.Extension.extension P gen) S' c' K' H'",
          "(IU11121.Extension.check P gen x) U' ↔ V.mem x U",
          'IU11122.OpenRecipeTrace.padding','V.Map p V.omega K',
          'IU11122.signed_old','IU11122.signedLT_check','IU11122.signedQ_check','IU11122.check_tag_one',
          'IU11122.signedCut_check','IU11122.old_omega','IU11122.make_event_list','IU11122.open_book',
          'IU11121.ProductSpace.union_event','IU11121.Extension.old_members','IU11121.Extension.old_ordered',
          'IU11121.Extension.old_iff',"∃ K' H' L U L' U', IU11122.OpenRecipeTrace P gen S c K H p L U S' c' K' H' L' U'"]:
    assert k in specific,k
for n,i,d in names:
    assert '#print axioms '+d+'\n' in (rc/'endpoint.stdin').read_text() and re.search(r'^@?'+re.escape(d)+r' : ∀',specific,re.M),d
expectedPath='original-workspace/opentrace/obj:'+(base/rc/'lean-version.receipt').read_text().splitlines()[1].split(' ',1)[1]
assert os.environ['LEAN_PATH']==expectedPath
for p in rc.glob('*.receipt'):
    data=p.read_text()
    assert 'exit 0\n' in data and 'warning:' not in data and 'error:' not in data,p
    assert 'LEAN_PATH '+expectedPath+'\n' in data,p
files=[Path(k) for k in ('modules.txt','check.py','export.py','inventory.py','CROSSWALK.md')]
files+=sorted(p for d in ['src','obj','receipt'] for p in Path(d).iterdir() if p!=rc/'manifest.tsv')
emit('manifest.tsv',header,[(p,*meta(p)) for p in files])
print('files',len(files),'new sources',len(new),'bytes',sum(int(r[3]) for r in new),'inputs',len(inputs),'closure',len(ordered),'exports',len(exports))
