"""Verify unchanged inputs and the checked extend sources and receipts."""
import csv, hashlib, os, re, shutil
from pathlib import Path
from check import flags

base = Path('@ORIGINAL_BUILD_ROOT@/integral')
stock = Path('@ORIGINAL_BUILD_ROOT@/reader/receipt')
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

pins = {'manifest.tsv': '34aa35e675f1f48ef8f05c9a5e5885a9c7fd794dd58cbb282a8f3dc49e8389fa', 'new.tsv': 'a010c11119672209c1ffd8533994ebefa52216328f11553c52cc29d4039acd10', 'inputs.tsv': '53a60c1f59c9fb14c69531f1d06a1c071c173b0a5db4c523093c7c661fc51ea8', 'order.txt': '9cb6ebbcc334a4497d8417ac6e67163349ae8263a5ac806dc58bdf62df94e23c', 'frozen.tsv': '991b670f3a6253ec120082341c8d0525959ff856f58a9fef3d7f69458ff1cd3a', 'axioms.receipt': '83dc8b8d46747be00393bc5eea953dedde7967abcd5f48f8baf4f7a5447cfbe4'}
for p,h in pins.items():assert meta(base/rc/p)[1]==h,p
for ix in ['manifest.tsv','frozen.tsv']:
    for r in read(base/rc/ix):assert meta(base/r['file'])==saved(r),r['file']
frozen=[Path(r['file']) for r in read(base/rc/'frozen.tsv')]+[base/rc/p for p in pins]
assert meta(stock/'stock.tsv')[1]=='2632f19f5370c5ac12b46a4b1749674e4f8d30db0ed13f5b9a23d155fc4d1637'
assert meta(stock/'mathlib.receipt')[1]=='47c448bab5595e0742a81603f790b07110bb47ddfd5341878abedd5961eb063b'
for r in read(stock/'stock.tsv'):
    assert shutil.which(Path(r['binary']).name)==r['binary'] and meta(r['binary'])==saved(r)
math=Path('@ORIGINAL_BUILD_ROOT@/claim/math')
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
assert (len(providers),len(prior))==(439,18)
assert sum(int(r['bytes']) for r in prior)==62341
assert prior[-1]['git_blob']=='7343af45338bf87193e58303471bdc1aeabe44c1'
archive_pin='archive-sha256:7a83d8c818ad8cf713fbce0c5f6c24fa2d9f12583509da71f8ee723b8d04b01a'
checkpoint_pin='manifest-sha256:'+pins['manifest.tsv']
prior_pins={r['module']:(checkpoint_pin,r['source'],r['git_blob']) for r in prior}
assert set(prior_pins)=={r['module'] for r in prior}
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
    role=r.get('role','LengthOuterPreservation')
    if n in prior_pins:
        commit,path,blob=prior_pins[n]
        assert blob==r['git_blob']
    else:
        commit,path=r['commit'],r['upstream']
    assert ((len(commit)==40 and path.startswith('invariants-and-universality/lean/')) or (commit in (archive_pin,checkpoint_pin,'manifest-sha256:e71dc76c2f4a80bc2b847e1a6a2fde6e29b723f6a382bcbb3daa7d3456ae3a58','manifest-sha256:f5baa0cac3f72e0bc0659d9d407fbad918057a9f9243d8519982b3976867874b') and path.startswith('src/'))) and Path(path).name==src.name
    inputs.append((role,r['order'],n,commit,path,src,*meta(src),obj,*meta(obj),ds))
modules=Path('modules.txt').read_text().splitlines()
assert len(modules)==len(set(modules))==16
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
    assert ds==(modules[i-1] if i else 'IU11122LengthOuterPreservation')
    for lineno,line in enumerate(data.decode().splitlines(),1):
        if line.startswith('theorem '):names.append((n,str(lineno),'IU11122.'+line.split()[1]))
    strict=(rc/(n+'-strict.receipt')).read_text()
    kernel=(rc/(n+'-kernel.receipt')).read_text()
    assert strict.startswith('command lean '+' '.join(flags)+' -R src -o '+str(obj)+' '+str(src)+' ')
    assert strict.endswith('input '+str(src)+' '+meta(src)[1]+'\nexit 0\noutput '+str(obj)+' '+meta(obj)[1]+'\n')
    assert kernel.startswith('command leanchecker -v '+n+' ') and kernel.endswith('input '+str(obj)+' '+meta(obj)[1]+'\nreplaying '+n+'\nexit 0\n')
    new.append((i+1,n,src,*meta(src),obj,*meta(obj),ds))
assert sum(int(r[3]) for r in new)==57407
assert new[-1][5]=='0ce76b1bd993a1a5f7be53b7ebae6883d274f172'
assert new[-1][4]=='63cd76d5f05c543f98fdcb7377c97fd9cb91a32ea47c5891d9ac823c7d9667a8'
assert new[-1][8]=='13f76b91e8435b6ad3e6089f52843dd1f1c12dd2eb41a78393a63c4a94f1d26e'
seen=set()
def trace(n):
    if n in seen or n not in deps:return
    seen.add(n)
    for i in deps[n]:trace(i)
trace(modules[-1])
ordered=[n for n in deps if n in seen]
original=(base/rc/'order.txt').read_text().splitlines()
assert len(ordered)==465 and ordered==original+modules
assert ordered[-17]=='IU11122LengthOuterPreservation'
assert all(int(r['reachable'])==int(r['module'] in seen) for r in providers)
for name,blob in [
 ('IU11122OpenCoverLower', '2e63d9867a5adc22e3dc5c607e6bdb4cbe9caf13'),
 ('IU11122RealGraphReader', '08b24fa521c680898948b82ebfb51f8c4fd3f262'),
 ('IU11122JointReadout', '38f0bd06db351879e80f60e282b28c0b4063cd9e'),
 ('IU11122CoordinateThinning', 'be073fd9fa120a12b5fa0e9c860fbf1bf3e0a389'),
 ('IU11122GroundSymbolThinning', '1979ce1f5ee04a952b431e4c0cf21687825bbf5c'),
 ('IU11122NamedSymbolStrings', 'd38cb79722f6a7488375add257ca080f2cb96e9b'),
 ('IU11122RetainedPositionLookup', '627a040c474da230b60fd90621e2eca672c23a39'),
 ('IU11122GroundIndexRoster', '1b43df6ccf2cc0b3f94abbb5d12ffbda4e1d1f35'),
 ('IU11122CutBank', '9dd3e73a290cf077dee860524db572bd7f707be3'),
 ('IU11122BinaryPushforward', '896bbdbcdb0f425f7a6b7c070112a7e4bb20d44c'),
 ('IU11122FactorMeasure', 'd908e6682eeba09fa7e43aa17f8cdfabdebab5d5'),
 ('IU11122RationalRayMass', '66910c831c61cb4def1b79dc9a572240d4483c20'),
 ('IU11122GroundRayRecipes', '2f7efa94643ae9d071341eb3eade005eb30d8573'),
 ('IU11121GenuineProduct', '8a141bd4bbf86d55953dc3f0b0d6c75cc5934b3a'),
 ('IU11121Interpreter', '0814bf17762f1a391d4240ea4f35ff8ff9bb6f7d'),
 ('IU11121FactorGround', 'dd589fb0b5fa57f14c4707d7cf046064fe8f9bef'),
 ('IU11121Boolean', 'e808513bdf15558a6746d7edab03f0b25bc626af'),
('IU11122OpenCatalog','dae07560d6ebef7dfe49869d5fc2d29957d53a95'),
 ('IU11122OpenDecoder','69df8ce7374dcc320e5a5742777f112678642337'),
 ('IU11122ClosedUnionTrace','aa70bfd0855835bb0ab164a4c6393639ec6574bb'),
 ('IU11122RecipeEvaluator','fb32e835f2ef335de11c7fb3eeaac59206fbc53f'),
 ('IU11122OpenSyntaxCheck','057043c06a4c46f3c299d5065c1054ee71460530'),
 ('IU11122SymbolGuard','e960b3eeb4c4af790fa561ad2029b0344792df90'),
 ('IU11122SymbolProjections','5269e1c1ecc8b5a06363366ac8841cf09a67544a'),
 ('IU11122CheckedRoster','d1a3cb9fcbc31901ff90b4bfcbc68e54713f11bd'),
 ('IU11122CheckedSymbols','e878861906d0fe48c0e528a0f6f98f5648951810'),
 ('IU11122CantorBorel','61e6fd24580efc6dff9cafda64d557639679bf16'),
 ('IU11122SignedBoundary','fd51429d05d7a7218947a44b4178912ae6030eaf'),
 ('IU11122FunctionValues','f76af5bfc199d1771491ff3c7f8945f43d48e0a7'),
 ('IU11122RationalOpenTrace','8bbc8d589184170b517137f67183f2f910665923'),
 ('IU11122OpenRecipeRun','c3d0c24280004c17d97a55a0d9198a4dc7e5f4ad'),
 ('IU11122BorelRays','3b6e2e2d7b06a56d50567c29fbee91c1a1ffa4a2'),
 ('IU11122SignedGraph','43b970796ed588fc21ea491bd68ec80b83e24089'),
 ('IU11122CountableAlphabet','526eb02cfbf8850277c1e4d3d6cfc57f7bc1c5ab'),
 ('IU11122InternalEvents','92b889f128201834680487c33090e1dfa9fa7fe7'),
 ('IU11122ImageBorel','d85d95905f4b36c4b3f1ef58ed0395a6ded55f1d'),
 ('CountableFamilies16410','4b7fdcc1b4a7e440c9f61b8c5fc490446cda159d'),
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
assert len(exports)==len(set(r['name'] for r in exports))==83
assert names==[(r['module'],r['line'],r['name']) for r in exports if r['kind']=='theorem']
from collections import Counter
assert Counter(r['kind'] for r in exports)=={"theorem":62,"def":21}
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
for k in ['IU11122.SignedCut V y','IU11122.Rays V S c','IU11122.SignedRayLaw V S c η',
          'IU11122.LebesgueLengthNull V Z','IU11122.OpenLength','IU11122.PrefixCeiling',
          'IU11122.NoNullHull V c η Z', 'IU11122.signed_box_bounds','IU11122.null_open_enclosure',
          'IU16410.ZFCModel.relate','IU16410.ZFCModel.select','IU11122.length_null_hull',
          'IU11122.signed_principal_null','IU11122.LengthAgreement V S','IU11122.AgreementFor V S c η',
          'IU11122.signed_length_null_iff','IU11122.length_agreement_iff',
          'IU11122.uniform_named_sections','IU11122.length_name_readback','IU11122.section_barrier','IU11122.length_outer_preservation','IU11122.closed_length_agreement','IU11122.UniversallyNullEmbedding','IU11122.closed_line_extension','IU11122.preservation_of_agreement','IU11122.agreement_random_product','IU11122.length_agreement_preservation']:
    assert k in specific,k
for n,i,d in names:
    assert '#print axioms '+d+'\n' in (rc/'endpoint.stdin').read_text() and re.search(r'^@?'+re.escape(d)+r' : ∀',specific,re.M),d
expectedPath='@ORIGINAL_BUILD_ROOT@/extend/obj:'+(base/rc/'lean-version.receipt').read_text().splitlines()[1].split(' ',1)[1]
assert os.environ['LEAN_PATH']==expectedPath
for p in rc.glob('*.receipt'):
    data=p.read_text()
    assert 'exit 0\n' in data and 'warning:' not in data and 'error:' not in data,p
    assert 'LEAN_PATH '+expectedPath+'\n' in data,p
files=[Path(k) for k in ('modules.txt','check.py','export.py','inventory.py','CROSSWALK.md')]
files+=sorted(p for d in ['src','obj','receipt'] for p in Path(d).iterdir() if p!=rc/'manifest.tsv')
emit('manifest.tsv',header,[(p,*meta(p)) for p in files])
print('files',len(files),'new sources',len(new),'bytes',sum(int(r[3]) for r in new),'inputs',len(inputs),'closure',len(ordered),'exports',len(exports))
