"""Verify unchanged predecessors and bind the signed regularity, Lusin and named finite-union budget reduction."""
import csv, hashlib, os, re, shutil
from pathlib import Path
from check import flags

base = Path('original-workspace/agreement')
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

pins = {'manifest.tsv': 'da9957f7b6779769d124df95d83a2cb04d664c55fa100c533097899e92b01ec0', 'new.tsv': 'f1572e5bc01d4fa58f108f92de377c5d358a8ed9a2529dae3f76330001bf2699', 'inputs.tsv': '1ce6b4db7690f8fe439048353830734be04496b33ac30528c3255070d161bc8c', 'order.txt': 'e301eca880ae621be4f5f5133b731a2523e49ed15b9003afb6a4f1db3c628113', 'frozen.tsv': '01fea7e3a847029d0cf3580d526f9a1ef253087c15f6e16b3c699b6f886a6e01', 'axioms.receipt': '6b08eb2cbfe275de4dc9dd94a279dd4cf283d233bbec284e945418ae575ab2b8'}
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
assert (len(providers),len(prior))==(351,29)
assert sum(int(r['bytes']) for r in prior)==125393
assert prior[-1]['git_blob']=='c8d86c1cf8f6658b5a40ebc7cfedbc46f9e8e54c'
public_pins={
  "IU11122AgreementCoverReduction": [
    "0eaba458870e7ae4cb7293252d170be267043320",
    "invariants-and-universality/lean/preserved-codex/11122-agreement-cover-reduction/src/IU11122AgreementCoverReduction.lean",
    "c8d86c1cf8f6658b5a40ebc7cfedbc46f9e8e54c"
  ],
  "IU11122AgreementReadback": [
    "0eaba458870e7ae4cb7293252d170be267043320",
    "invariants-and-universality/lean/preserved-codex/11122-agreement-cover-reduction/src/IU11122AgreementReadback.lean",
    "00ce9782b3ef48425881d1b73faa4c584295057e"
  ],
  "IU11122BaireDigitGuard": [
    "0eaba458870e7ae4cb7293252d170be267043320",
    "invariants-and-universality/lean/preserved-codex/11122-agreement-cover-reduction/src/IU11122BaireDigitGuard.lean",
    "f3f78ee887138d8b7161d80ab74542cede8cee32"
  ],
  "IU11122BinaryInterior": [
    "0eaba458870e7ae4cb7293252d170be267043320",
    "invariants-and-universality/lean/preserved-codex/11122-agreement-cover-reduction/src/IU11122BinaryInterior.lean",
    "4c7b47974bf521e43a5cf0e79a983e84cd1fd5e3"
  ],
  "IU11122ChartFeed": [
    "0eaba458870e7ae4cb7293252d170be267043320",
    "invariants-and-universality/lean/preserved-codex/11122-agreement-cover-reduction/src/IU11122ChartFeed.lean",
    "b3115bf3442f38ea09abe0ef1e454e69470eb54a"
  ],
  "IU11122ConditionPatch": [
    "0eaba458870e7ae4cb7293252d170be267043320",
    "invariants-and-universality/lean/preserved-codex/11122-agreement-cover-reduction/src/IU11122ConditionPatch.lean",
    "f10c9adb64f6e7a8af347d68bb5fc6742b7ff053"
  ],
  "IU11122ExtensionBorelAgreement": [
    "0eaba458870e7ae4cb7293252d170be267043320",
    "invariants-and-universality/lean/preserved-codex/11122-agreement-cover-reduction/src/IU11122ExtensionBorelAgreement.lean",
    "90cca14b2673d7b4df3e900b07997a00675887dc"
  ],
  "IU11122FiniteGraphWindows": [
    "0eaba458870e7ae4cb7293252d170be267043320",
    "invariants-and-universality/lean/preserved-codex/11122-agreement-cover-reduction/src/IU11122FiniteGraphWindows.lean",
    "637001a665754e8cf2f0dba4bbb57b0813bbfc3e"
  ],
  "IU11122FiniteSectionTest": [
    "0eaba458870e7ae4cb7293252d170be267043320",
    "invariants-and-universality/lean/preserved-codex/11122-agreement-cover-reduction/src/IU11122FiniteSectionTest.lean",
    "fabcb8597ed17166b79d79a146de20f739c9cc70"
  ],
  "IU11122FullGraphCondition": [
    "0eaba458870e7ae4cb7293252d170be267043320",
    "invariants-and-universality/lean/preserved-codex/11122-agreement-cover-reduction/src/IU11122FullGraphCondition.lean",
    "fcb05bedd6c96b359512ba3b9895c231984bbc2f"
  ],
  "IU11122FullParameterLocus": [
    "0eaba458870e7ae4cb7293252d170be267043320",
    "invariants-and-universality/lean/preserved-codex/11122-agreement-cover-reduction/src/IU11122FullParameterLocus.lean",
    "c6d7950c3a45484a6259869d9c319b9840b63350"
  ],
  "IU11122GroundAgreementSet": [
    "0eaba458870e7ae4cb7293252d170be267043320",
    "invariants-and-universality/lean/preserved-codex/11122-agreement-cover-reduction/src/IU11122GroundAgreementSet.lean",
    "30a35a0a50da6c3bfd22c2bf9bb806019135ba35"
  ],
  "IU11122GroundFamilyCondition": [
    "0eaba458870e7ae4cb7293252d170be267043320",
    "invariants-and-universality/lean/preserved-codex/11122-agreement-cover-reduction/src/IU11122GroundFamilyCondition.lean",
    "f7164ec2f055e96d4b98d80d5ddc6572a6c5ea8d"
  ],
  "IU11122JointFullLocus": [
    "0eaba458870e7ae4cb7293252d170be267043320",
    "invariants-and-universality/lean/preserved-codex/11122-agreement-cover-reduction/src/IU11122JointFullLocus.lean",
    "5c8a396033cd33ffa5a26d0ad96239c59d90a4a7"
  ],
  "IU11122JointInputBorel": [
    "0eaba458870e7ae4cb7293252d170be267043320",
    "invariants-and-universality/lean/preserved-codex/11122-agreement-cover-reduction/src/IU11122JointInputBorel.lean",
    "ae12b91db8181db8819a2cd4f952766bfb77cd00"
  ],
  "IU11122JointOpenSections": [
    "0eaba458870e7ae4cb7293252d170be267043320",
    "invariants-and-universality/lean/preserved-codex/11122-agreement-cover-reduction/src/IU11122JointOpenSections.lean",
    "7cb716fe411528395432f397e17ede6afe2c6cf5"
  ],
  "IU11122NamedBorelFeed": [
    "0eaba458870e7ae4cb7293252d170be267043320",
    "invariants-and-universality/lean/preserved-codex/11122-agreement-cover-reduction/src/IU11122NamedBorelFeed.lean",
    "685f9bfa020814bc12a1c542c0997ead62931ff0"
  ],
  "IU11122NamedOpenHull": [
    "0eaba458870e7ae4cb7293252d170be267043320",
    "invariants-and-universality/lean/preserved-codex/11122-agreement-cover-reduction/src/IU11122NamedOpenHull.lean",
    "cd49f1915561fec79ecc5cde00b212caf2a05ba9"
  ],
  "IU11122OldDomainName": [
    "0eaba458870e7ae4cb7293252d170be267043320",
    "invariants-and-universality/lean/preserved-codex/11122-agreement-cover-reduction/src/IU11122OldDomainName.lean",
    "a07f17ce37a3c360e5579ef1fb9da0f7101a3c45"
  ],
  "IU11122OpenQueryTruth": [
    "0eaba458870e7ae4cb7293252d170be267043320",
    "invariants-and-universality/lean/preserved-codex/11122-agreement-cover-reduction/src/IU11122OpenQueryTruth.lean",
    "188ff9e1db1b09da44e57df108ae1854a8ab26a9"
  ],
  "IU11122OpenSections": [
    "0eaba458870e7ae4cb7293252d170be267043320",
    "invariants-and-universality/lean/preserved-codex/11122-agreement-cover-reduction/src/IU11122OpenSections.lean",
    "a3b7b9408fd99192d5d3bc372a374f45dc328f84"
  ],
  "IU11122PatchedOldName": [
    "0eaba458870e7ae4cb7293252d170be267043320",
    "invariants-and-universality/lean/preserved-codex/11122-agreement-cover-reduction/src/IU11122PatchedOldName.lean",
    "3520c85b574980707fdef8dde7e175a6f413acc6"
  ],
  "IU11122PositiveSectionFactor": [
    "0eaba458870e7ae4cb7293252d170be267043320",
    "invariants-and-universality/lean/preserved-codex/11122-agreement-cover-reduction/src/IU11122PositiveSectionFactor.lean",
    "cda88ba71c6b86738ad4afc0afc605cdd4b55052"
  ],
  "IU11122ProductSectionMaps": [
    "0eaba458870e7ae4cb7293252d170be267043320",
    "invariants-and-universality/lean/preserved-codex/11122-agreement-cover-reduction/src/IU11122ProductSectionMaps.lean",
    "39a8970662a083b592944494753a4a7e6ffd7a71"
  ],
  "IU11122ProjectedWordBits": [
    "0eaba458870e7ae4cb7293252d170be267043320",
    "invariants-and-universality/lean/preserved-codex/11122-agreement-cover-reduction/src/IU11122ProjectedWordBits.lean",
    "dec697e328d078613e9755fbd8fa418d2400b0b6"
  ],
  "IU11122SignedLineQuantile": [
    "0eaba458870e7ae4cb7293252d170be267043320",
    "invariants-and-universality/lean/preserved-codex/11122-agreement-cover-reduction/src/IU11122SignedLineQuantile.lean",
    "8f54f0a1ac3e20327f7436d256e97f955ec69b67"
  ],
  "IU11122SignedRayProbability": [
    "0eaba458870e7ae4cb7293252d170be267043320",
    "invariants-and-universality/lean/preserved-codex/11122-agreement-cover-reduction/src/IU11122SignedRayProbability.lean",
    "61dcfcf26206ba1c4bb1502c5b340cc647c024c1"
  ],
  "IU11122TotalBaireCode": [
    "0eaba458870e7ae4cb7293252d170be267043320",
    "invariants-and-universality/lean/preserved-codex/11122-agreement-cover-reduction/src/IU11122TotalBaireCode.lean",
    "56f1761445827f19eb1e75cec7002bebd269c8e0"
  ],
  "IU11122TotalGraphFormula": [
    "0eaba458870e7ae4cb7293252d170be267043320",
    "invariants-and-universality/lean/preserved-codex/11122-agreement-cover-reduction/src/IU11122TotalGraphFormula.lean",
    "4b916a81aa93aac48069d0ba01c309bdacd652cb"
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
    role=r.get('role','AgreementCoverReduction')
    if n in public_pins:
        commit,path,blob=public_pins[n]
        assert blob==r['git_blob']
    else:
        commit,path=r['commit'],r['upstream']
    assert len(commit)==40 and path.startswith('invariants-and-universality/lean/') and Path(path).name==src.name
    inputs.append((role,r['order'],n,commit,path,src,*meta(src),obj,*meta(obj),ds))
modules=Path('modules.txt').read_text().splitlines()
assert len(modules)==len(set(modules))==24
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
    assert ds==(modules[i-1] if i else 'IU11122AgreementCoverReduction')+(',IU11122OpenCoverLower' if n=='IU11122LengthEnclosure' else '')
    for lineno,line in enumerate(data.decode().splitlines(),1):
        if line.startswith('theorem '):names.append((n,str(lineno),'IU11122.'+line.split()[1]))
    strict=(rc/(n+'-strict.receipt')).read_text()
    kernel=(rc/(n+'-kernel.receipt')).read_text()
    assert strict.startswith('command lean '+' '.join(flags)+' -R src -o '+str(obj)+' '+str(src)+' ')
    assert strict.endswith('input '+str(src)+' '+meta(src)[1]+'\nexit 0\noutput '+str(obj)+' '+meta(obj)[1]+'\n')
    assert kernel.startswith('command leanchecker -v '+n+' ') and kernel.endswith('input '+str(obj)+' '+meta(obj)[1]+'\nreplaying '+n+'\nexit 0\n')
    new.append((i+1,n,src,*meta(src),obj,*meta(obj),ds))
assert sum(int(r[3]) for r in new)==94775
assert new[-1][5]=='0f1e7f7d214a0c7a8502ae198af20cd46d95e066'
assert new[-1][4]=='a3d828dec9731d02a9a0dcf588e43b8d48d35f5a0acbee2066d53aedd737ae10'
assert new[-1][8]=='2afb3ec90ced2a2ab5ddf9e15e43f1556ee3a30167a57cb7c505e69c6ddbf2c1'
seen=set()
def trace(n):
    if n in seen or n not in deps:return
    seen.add(n)
    for i in deps[n]:trace(i)
trace(modules[-1])
ordered=[n for n in deps if n in seen]
original=(base/rc/'order.txt').read_text().splitlines()
assert len(ordered)==396 and [n for n in ordered if n!='IU11122OpenCoverLower']==original+modules
assert ordered[-25]=='IU11122AgreementCoverReduction'
assert all(int(r['reachable'])==int(r['module'] in seen and r['module']!='IU11122OpenCoverLower') for r in providers)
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
assert len(exports)==len(set(r['name'] for r in exports))==110
assert names==[(r['module'],r['line'],r['name']) for r in exports if r['kind']=='theorem']
from collections import Counter
assert Counter(r['kind'] for r in exports)=={'theorem':89,'def':21}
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
for k in ['IU11122.SignedCut V z','IU11122.Rays V S c','IU11122.SignedRayLaw V S c η',
          'IU11122.LebesgueLengthNull V Z','IU11122.OpenLength','IU11122.Small','IU11122.SignedBox',
          'IU11122.NoNullHull V c η Z', 'IU11121.FairProduct V.toSets k j x b μ',
          "IU11122.NamedBudgetObstruction fair P gen S c η Z p S' c' η'",'IU11122.ChargedRecipes',
          "IU11122.ArrayBudget", "IU11121.Extension.check P gen Z", 'IU11122.JointFullLocus',
          'IU11122.LineRegular','IU11122.LineContinuousOn','IU11122.obstruction_iff_null_hull',
          'IU11122.signed_budget_reduction','IU11122.signed_box_bounds','IU11122.signed_bounded_lusin',
          'IU11122.positive_cover_reduction','IU11122.signed_ray_probability','IU11122.signed_line_regularity',
          'IU16410.ZFCModel.relate','IU16410.ZFCModel.select','IU11122.length_null_hull',
          'IU11122.signed_principal_null','IU11122.charged_iff_null','IU11122.open_cover_reaches']:
    assert k in specific,k
for n,i,d in names:
    assert '#print axioms '+d+'\n' in (rc/'endpoint.stdin').read_text() and re.search(r'^@?'+re.escape(d)+r' : ∀',specific,re.M),d
expectedPath='original-workspace/rise/obj:'+(base/rc/'lean-version.receipt').read_text().splitlines()[1].split(' ',1)[1]
assert os.environ['LEAN_PATH']==expectedPath
for p in rc.glob('*.receipt'):
    data=p.read_text()
    assert 'exit 0\n' in data and 'warning:' not in data and 'error:' not in data,p
    assert 'LEAN_PATH '+expectedPath+'\n' in data,p
files=[Path(k) for k in ('modules.txt','check.py','export.py','inventory.py','CROSSWALK.md')]
files+=sorted(p for d in ['src','obj','receipt'] for p in Path(d).iterdir() if p!=rc/'manifest.tsv')
emit('manifest.tsv',header,[(p,*meta(p)) for p in files])
print('files',len(files),'new sources',len(new),'bytes',sum(int(r[3]) for r in new),'inputs',len(inputs),'closure',len(ordered),'exports',len(exports))
