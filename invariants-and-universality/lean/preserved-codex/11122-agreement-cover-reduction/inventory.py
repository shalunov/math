"""Verify unchanged predecessors and bind the agreement and full conditional section reduction."""
import csv, hashlib, os, re, shutil
from pathlib import Path
from check import flags

base = Path('original-workspace/rayeval')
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

pins = {'manifest.tsv': 'd9cd9877a7e6de28267faa9ef0c1abd2d2174f2e56433c8ffad8bdcda25ff859', 'new.tsv': '2c9f20e9a6756fc70c4518e4fafbff41726796c47d8234f7a7d16a541ecde38d', 'inputs.tsv': '6640dc396493b98a9e6c2494367a90f8c7b7779a2a2f3ecd31e528382e8b0c37', 'order.txt': '4a870892218bf4cfe2b8573434068c9d023c12b917833512bda3267bcc11f4ab', 'frozen.tsv': 'e8fba042763afba522ce502bdb71d703813f313ba59b23b8c02ac6be5521666c', 'axioms.receipt': 'd94c4e1c9f858200c32341784fb155d7dddf710eba14715c8d32dec0a92aa1cf'}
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
assert (len(providers),len(prior))==(346,5)
assert sum(int(r['bytes']) for r in prior)==17743
assert prior[-1]['git_blob']=='1aca673607889dfcc73fa1064b0566f43a0feaa3'
public_pins={
  "IU11122CheckedRayTable": [
    "5ac46cdc6382fb63203d6643dc69275cef2174fe",
    "invariants-and-universality/lean/preserved-codex/11122-guarded-ray-extension/src/IU11122CheckedRayTable.lean",
    "ea1b25cf5df3d77e85eafba5e524427e25248698"
  ],
  "IU11122GuardedRayExtension": [
    "5ac46cdc6382fb63203d6643dc69275cef2174fe",
    "invariants-and-universality/lean/preserved-codex/11122-guarded-ray-extension/src/IU11122GuardedRayExtension.lean",
    "1aca673607889dfcc73fa1064b0566f43a0feaa3"
  ],
  "IU11122RayEventRows": [
    "5ac46cdc6382fb63203d6643dc69275cef2174fe",
    "invariants-and-universality/lean/preserved-codex/11122-guarded-ray-extension/src/IU11122RayEventRows.lean",
    "7c4f1d0e7d2155a640c687c4d85e618b69d6802d"
  ],
  "IU11122RayTableDecoder": [
    "5ac46cdc6382fb63203d6643dc69275cef2174fe",
    "invariants-and-universality/lean/preserved-codex/11122-guarded-ray-extension/src/IU11122RayTableDecoder.lean",
    "df9418bdb44ab14d94bb6f630e09b098df71bb66"
  ],
  "IU11122SignedRowGuard": [
    "5ac46cdc6382fb63203d6643dc69275cef2174fe",
    "invariants-and-universality/lean/preserved-codex/11122-guarded-ray-extension/src/IU11122SignedRowGuard.lean",
    "9bfa53fe6c0ef07bceeee252754c9cbcbb0042db"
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
    role=r.get('role','GuardedRayExtension')
    if n in public_pins:
        commit,path,blob=public_pins[n]
        assert blob==r['git_blob']
    else:
        commit,path=r['commit'],r['upstream']
    assert len(commit)==40 and path.startswith('invariants-and-universality/lean/') and Path(path).name==src.name
    inputs.append((role,r['order'],n,commit,path,src,*meta(src),obj,*meta(obj),ds))
modules=Path('modules.txt').read_text().splitlines()
assert len(modules)==len(set(modules))==29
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
    assert ds==(modules[i-1] if i else 'IU11122GuardedRayExtension')
    for lineno,line in enumerate(data.decode().splitlines(),1):
        if line.startswith('theorem '):names.append((n,str(lineno),'IU11122.'+line.split()[1]))
    strict=(rc/(n+'-strict.receipt')).read_text()
    kernel=(rc/(n+'-kernel.receipt')).read_text()
    assert strict.startswith('command lean '+' '.join(flags)+' -R src -o '+str(obj)+' '+str(src)+' ')
    assert strict.endswith('input '+str(src)+' '+meta(src)[1]+'\nexit 0\noutput '+str(obj)+' '+meta(obj)[1]+'\n')
    assert kernel.startswith('command leanchecker -v '+n+' ') and kernel.endswith('input '+str(obj)+' '+meta(obj)[1]+'\nreplaying '+n+'\nexit 0\n')
    new.append((i+1,n,src,*meta(src),obj,*meta(obj),ds))
assert sum(int(r[3]) for r in new)==125393
assert new[-1][5]=='c8d86c1cf8f6658b5a40ebc7cfedbc46f9e8e54c'
assert new[-1][4]=='43a221bd44b9ee7b7a7beac0bc2b8ef31b93c7c8960ca386410fed43fbfacb3f'
assert new[-1][8]=='5559696dd5566f43c38e9e38ad8138debdab43840ec4e0a2b90571620e13d00c'
seen=set()
def trace(n):
    if n in seen or n not in deps:return
    seen.add(n)
    for i in deps[n]:trace(i)
trace(modules[-1])
ordered=[n for n in deps if n in seen]
original=(base/rc/'order.txt').read_text().splitlines()
assert len(ordered)==371 and ordered==original+modules
assert ordered[-30]=='IU11122GuardedRayExtension'
assert all(int(r['reachable'])==int(r['module'] in seen) for r in providers)
for name,blob in [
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
assert len(exports)==len(set(r['name'] for r in exports))==191
assert names==[(r['module'],r['line'],r['name']) for r in exports if r['kind']=='theorem']
from collections import Counter
assert Counter(r['kind'] for r in exports)=={'theorem':100,'def':36,'structure':6,'constructor':6,'projection':43}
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
for k in ['IU11122.SignedCut V z','IU11122.Rays V S β','IU11121.Probability V.toSets S β η',
          'IU11122.AgreementFor V S β η','IU11122.UniversallyNullOn V S β Ξ',
          'IU11122.NoNullHull V β η A', 'IU11121.FairProduct V.toSets k j x b μ',
          "IU11122.CoverReduction fair P gen S β η A S' β'",'IU11122.FullGraphBelow',
          "(IU11121.Extension.extension P gen).app f' y", "IU11121.Extension.check P gen A",
          'IU11122.RealReadout','IU11122.GuardedRayExtension','IU11122.RetainedRosters',
          'IU11122.NamedBits','IU11122.ChartFeed.atWord','IU11122.JointReader.measurable',
          'IU11122.BaireCodes.typed','IU11122.SignedQuantile.inverse','IU11122.SignedRayLaw',
          'IU11122.FullLineFormula','IU11121.Extension.satisfaction','IU11122.full_graph_condition',
          'IU11122.NamedSymbolStrings','IU11122.agreement_readback','IU11122.extension_borel_agreement',
          'IU11122.RecipeCovers','IU11122.Bank','IU11122.full_parameter_locus',
          'IU11122.SectionFactor.positive','IU11122.SectionFactor.law','IU11122.JointFullLocus.realSections',
          'IU11122.JointFullLocus.full','IU11122.named_open_hull','IU11122.agreement_cover_reduction',
          'IU16410.ZFCModel.relate','IU16410.ZFCModel.select','IU11122.real_graph_reader',
          'IU11122.guarded_ray_extension','IU11122.ground_index_roster','IU11122.section_truth']:
    assert k in specific,k
for n,i,d in names:
    assert '#print axioms '+d+'\n' in (rc/'endpoint.stdin').read_text() and re.search(r'^@?'+re.escape(d)+r' : ∀',specific,re.M),d
expectedPath='original-workspace/agreement/obj:'+(base/rc/'lean-version.receipt').read_text().splitlines()[1].split(' ',1)[1]
assert os.environ['LEAN_PATH']==expectedPath
for p in rc.glob('*.receipt'):
    data=p.read_text()
    assert 'exit 0\n' in data and 'warning:' not in data and 'error:' not in data,p
    assert 'LEAN_PATH '+expectedPath+'\n' in data,p
files=[Path(k) for k in ('modules.txt','check.py','export.py','inventory.py','CROSSWALK.md')]
files+=sorted(p for d in ['src','obj','receipt'] for p in Path(d).iterdir() if p!=rc/'manifest.tsv')
emit('manifest.tsv',header,[(p,*meta(p)) for p in files])
print('files',len(files),'new sources',len(new),'bytes',sum(int(r[3]) for r in new),'inputs',len(inputs),'closure',len(ordered),'exports',len(exports))
