"""Verify unchanged predecessors and bind the traces of closed unions and their relative complements."""
import csv, hashlib, os, re, shutil
from pathlib import Path
from check import flags

base = Path('original-workspace/opentrace')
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

pins = {'manifest.tsv': '5a314515552d24d6b6b7f85bdb4965f285db7a734852353a0468fe3b8195eb95', 'new.tsv': '37e5c6118e6e2ea93fad26271621715990f9acdbc823a728eb16e9402ff1f0d3', 'inputs.tsv': '0331dfbf69a88e91b8bc7df12bd0e93cbbd589232b4353cca53accb6d581b07f', 'order.txt': '03c713b1c7716af75f7c6a6b5f99d3b86713e8b06a01335f1f686a95d7eb6a3f', 'frozen.tsv': '9652aae4c66ee6bf32ef840d6ef56996db71b085dc39dd0a2eef2ab1087e70c9', 'axioms.receipt': '5c5eca5619cbd76ca720def4e61cf23e960afff527361dc56663f9e5a710d192'}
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
assert (len(providers),len(prior))==(333,4)
assert sum(int(r['bytes']) for r in prior)==13575
assert prior[-1]['git_blob']=='8bbc8d589184170b517137f67183f2f910665923'
public_pins={
  "IU11122OpenSyntaxCheck": [
    "11cd87e904fa6bb0fc6bb03a235f9206fd6d0648",
    "invariants-and-universality/lean/preserved-codex/11122-rational-open-trace/src/IU11122OpenSyntaxCheck.lean",
    "057043c06a4c46f3c299d5065c1054ee71460530"
  ],
  "IU11122OpenTagTrace": [
    "11cd87e904fa6bb0fc6bb03a235f9206fd6d0648",
    "invariants-and-universality/lean/preserved-codex/11122-rational-open-trace/src/IU11122OpenTagTrace.lean",
    "2a55936e78938a5cabb02f8c88ea48de3f17b654"
  ],
  "IU11122OpenRecipeRun": [
    "11cd87e904fa6bb0fc6bb03a235f9206fd6d0648",
    "invariants-and-universality/lean/preserved-codex/11122-rational-open-trace/src/IU11122OpenRecipeRun.lean",
    "c3d0c24280004c17d97a55a0d9198a4dc7e5f4ad"
  ],
  "IU11122RationalOpenTrace": [
    "11cd87e904fa6bb0fc6bb03a235f9206fd6d0648",
    "invariants-and-universality/lean/preserved-codex/11122-rational-open-trace/src/IU11122RationalOpenTrace.lean",
    "8bbc8d589184170b517137f67183f2f910665923"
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
    role=r.get('role','RationalOpenTrace')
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
    assert ds==(modules[i-1] if i else 'IU11122RationalOpenTrace')
    for lineno,line in enumerate(data.decode().splitlines(),1):
        if line.startswith('theorem '):names.append((n,str(lineno),'IU11122.'+line.split()[1]))
    strict=(rc/(n+'-strict.receipt')).read_text()
    kernel=(rc/(n+'-kernel.receipt')).read_text()
    assert strict.startswith('command lean '+' '.join(flags)+' -R src -o '+str(obj)+' '+str(src)+' ')
    assert strict.endswith('input '+str(src)+' '+meta(src)[1]+'\nexit 0\noutput '+str(obj)+' '+meta(obj)[1]+'\n')
    assert kernel.startswith('command leanchecker -v '+n+' ') and kernel.endswith('input '+str(obj)+' '+meta(obj)[1]+'\nreplaying '+n+'\nexit 0\n')
    new.append((i+1,n,src,*meta(src),obj,*meta(obj),ds))
assert sum(int(r[3]) for r in new)==19635
assert new[-1][5]=='aa70bfd0855835bb0ab164a4c6393639ec6574bb'
assert new[-2][5]=='ac034a6b049390ff04a7445fff9047be9122e19b'
seen=set()
def trace(n):
    if n in seen or n not in deps:return
    seen.add(n)
    for i in deps[n]:trace(i)
trace(modules[-1])
ordered=[n for n in deps if n in seen]
original=(base/rc/'order.txt').read_text().splitlines()
assert len(ordered)==333 and ordered==original+modules
assert ordered[-6]=='IU11122RationalOpenTrace'
assert all(int(r['reachable'])==int(r['module'] in seen) for r in providers)
for name,blob in [('IU11122OpenCatalog','dae07560d6ebef7dfe49869d5fc2d29957d53a95'),
 ('IU11122OpenDecoder','69df8ce7374dcc320e5a5742777f112678642337'),
 ('IU11122ChargeGuards','0bf0123c3adeba983eaab3f86d4e32e8f3b4ce9c'),
 ('IU11122ImageBorel','d85d95905f4b36c4b3f1ef58ed0395a6ded55f1d'),
 ('IU11122CheckedSymbols','e878861906d0fe48c0e528a0f6f98f5648951810'),
 ('IU11122OldArithmetic','88a116b34896d4bc5a59d59ad0233eca8bc73b1d'),
 ('IU11121Generated','fc1502a8da0e2a4d06f6b62ffd97881d20dd43f1'),
 ('IU11121Preimages','fcef9496ae2b60da56f337771a4694ff72af4a34'),
 ('IU11121Language','f45a52f9f6c2ff7a157cbc0d93289c3f3def2371'),
 ('IU11121Carrier','18a2a62df6062a4002f3bca5060080740664e7d3'),
 ('ContinuumSize16410','1658fe8b67f82397e5c65a9a5a64d8e51a6338e4'),
 ('Selection16410','b8d27baca7f118db132d000b28ce8841404b80cb')]:
    assert name in seen and any(r['module']==name and r['git_blob']==blob for r in providers)
(rc/'order.txt').write_text(''.join(n+'\n' for n in ordered))
tail='source bytes sha256 git_blob object object_bytes object_sha256 object_git_blob direct_imports'
emit('new.tsv','order module '+tail,new)
emit('inputs.tsv','role order module commit upstream '+tail+' reachable',[(*row,int(row[2] in seen)) for row in inputs])
exports=read(rc/'exports.tsv')
assert len(exports)==len(set(r['name'] for r in exports))==61
assert names==[(r['module'],r['line'],r['name']) for r in exports if r['kind']=='theorem']
from collections import Counter
assert Counter(r['kind'] for r in exports)=={'theorem':18,'def':2,'structure':4,'constructor':4,'projection':33}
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
assert not re.search(r'Extension.check P gen (H|L|U|t|A|B|F|J)\b',specific)
for k in ['IU11122.OpenBook V S c K H',"IU11122.OpenBook (IU11121.Extension.extension P gen) S' c' K' H'",
          'V.mem p R ↔ V.Map p V.omega K','IU11122.RawEventList V K H c p L ∧ IU11121.ProductSpace.CodedUnion V V.omega L U',
          'IU11122.RecipeEvaluator.graph : V.Map t R c','IU11122.RationalLayers.input : V.Map Q V.omega R',
          'V.Map A V.omega c','V.Map B V.omega c','V.app A n = V.app t (V.app Q n)',
          'IU11121.Diff V.toSets S (V.app A n) (V.app B n)','V.mem F c','V.mem J c',
          'IU11121.UnionSeq V.toSets B F','IU11121.Diff V.toSets S F J',
          'V.mem x F ↔ V.mem x S ∧ ∃ n, V.mem n V.omega ∧ ¬V.mem x (V.app A n)',
          'IU11122.RationalLayers.gTest','IU11122.RecipeRosterCheck.inclusion','IU11122.RecipeRosterCheck.allRows',
          "IU11122.RationalLayerTrace.fresh : IU11122.RationalLayers (IU11121.Extension.extension P gen) S' c' K' H' R'",
          'IU11122.RationalLayerTrace.openTrace','IU11122.RationalLayerTrace.closedTrace',
          "(IU11121.Extension.check P gen x) F' ↔ V.mem x F","(IU11121.Extension.check P gen x) J' ↔ V.mem x J",
          "IU11122.RationalLayerTrace P gen S c K H R Q t A B F J S' c' K' H' R' t' A' B' F' J'",
          'IU11122.interpret_open_recipe','IU11122.supplied_open_book_trace','IU11122.check_open_recipe',
          'IU11122.signedCut_check','IU11122.old_omega','IU11122.open_book','IU11122.compose_internal',
          'IU16410.ZFCModel.relate','IU16410.ZFCModel.select','IU16410.ZFCModel.map_ext',
          'IU11121.ProductSpace.union_event','IU11121.Extension.old_members','IU11121.Extension.old_iff']:
    assert k in specific,k
for n,i,d in names:
    assert '#print axioms '+d+'\n' in (rc/'endpoint.stdin').read_text() and re.search(r'^@?'+re.escape(d)+r' : ∀',specific,re.M),d
expectedPath='original-workspace/depthtwo/obj:'+(base/rc/'lean-version.receipt').read_text().splitlines()[1].split(' ',1)[1]
assert os.environ['LEAN_PATH']==expectedPath
for p in rc.glob('*.receipt'):
    data=p.read_text()
    assert 'exit 0\n' in data and 'warning:' not in data and 'error:' not in data,p
    assert 'LEAN_PATH '+expectedPath+'\n' in data,p
files=[Path(k) for k in ('modules.txt','check.py','export.py','inventory.py','CROSSWALK.md')]
files+=sorted(p for d in ['src','obj','receipt'] for p in Path(d).iterdir() if p!=rc/'manifest.tsv')
emit('manifest.tsv',header,[(p,*meta(p)) for p in files])
print('files',len(files),'new sources',len(new),'bytes',sum(int(r[3]) for r in new),'inputs',len(inputs),'closure',len(ordered),'exports',len(exports))
