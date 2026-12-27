"""Read-only verification of preceding inputs and the current source/receipt bytes.
Only the binary pushforward checkpoint's own inventories are written."""
from pathlib import Path
import hashlib, re, csv, shutil
from collections import Counter
from check import flags
prior=Path('original-workspace/chart')
orig=Path('original-workspace/reader')
rc=Path('receipt')
def meta(p):
 p=Path(p)
 assert p.is_file() and not p.is_symlink(),p
 b=p.read_bytes()
 return (str(len(b)),hashlib.sha256(b).hexdigest(),hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def table(p):
 with Path(p).open() as f:return list(csv.DictReader(f,delimiter='\t'))
def emit(p,header,rows):
 with (rc/p).open('w') as f:
  w=csv.writer(f,delimiter='\t',lineterminator='\n')
  w.writerow(header.split());w.writerows(rows)
def imports(p):
 return re.findall(r'^(?:(?:public|meta|private) )*import (?:all )?([.\w]+)',p.read_text(),re.M)
def saved(r,tag=''):
 return tuple(r[tag+k] for k in ['bytes','sha256','git_blob'])
header='file bytes sha256 git_blob'
pins=[
 ('manifest.tsv','816cebdeb04d4728b51cf6213a1ed356f6dcc848267f90e86128e8179cca646a'),
 ('new.tsv','f51136bacfa2cfbeff6cbdb3fabbb1608a53689c1fbe9a84f5ed10ddf30ef6e0'),
 ('inputs.tsv','ca4e29a84def3bf3972d121f100e6e9237f566606ca42ef6097eef00c0170622'),
 ('axioms.receipt','164f0913e164e7ca3b1df077d83e328b18ecf06e0c479954a4b484bd0651e1a6')]
for path,h in pins:assert meta(prior/rc/path)[1]==h
for r in table(prior/rc/'manifest.tsv'):
 assert meta(prior/r['file'])==saved(r)
old=[Path(r['file']) for r in table(prior/rc/'frozen.tsv')]
for r in table(prior/rc/'frozen.tsv'):assert meta(r['file'])==saved(r)
frozen=old+[prior/rc/n for n in ['manifest.tsv','new.tsv','inputs.tsv','order.txt','frozen.tsv','axioms.receipt']]
emit('frozen.tsv',header,[(p,*meta(p)) for p in frozen])
assert meta(orig/rc/'manifest.tsv')[1]=='9349efd702322725538ecb5f38d9bbd7b5d578cf0e4024f524c51cf463da5b85'
for r in table(orig/rc/'stock.tsv'):
 assert shutil.which(Path(r['binary']).name)==r['binary']
 assert meta(r['binary'])==saved(r)
assert '56a005855ea17e0b0958f73ec801ae140b0a1679' in (orig/rc/'mathlib.receipt').read_text()
assert '4.35.0' in (rc/'lean-version.receipt').read_text()
oldInputs=table(prior/rc/'inputs.tsv')
oldReader=table(prior/rc/'new.tsv')
assert len(oldReader)==26 and len(oldInputs)==228
assert sum(int(r['bytes']) for r in oldReader)==110593
expected={
 'IU11122RealGraphReader':'08b24fa521c680898948b82ebfb51f8c4fd3f262',
 'IU11121GroundMeasure':'093d453e10e196bb68c38d02c40f493c2419ec69',
 'IU11122JointReadout':'38f0bd06db351879e80f60e282b28c0b4063cd9e',
 'IU11122Dyadic':'cd67f3966eedeb76c401188cf2f65e57a7736fc4',
 'IU11121Language':'f45a52f9f6c2ff7a157cbc0d93289c3f3def2371',
 'IU11121Subsets':'7d04485b68ef5f88c7ccec147abaf76bd6ca3391',
 'IU11121GenuineProduct':'8a141bd4bbf86d55953dc3f0b0d6c75cc5934b3a',
 'IU11122CutBank':'9dd3e73a290cf077dee860524db572bd7f707be3',
 'IU11122SignedReadout':'5241c90e3a476c8601f84c7924f5b63bac697303',
 'IU11122PatternReader':'08de7b0144660837743cf0db6993e1381af6a915'}
signed={"ref":"fdbf43eda08dba273ab8d982e185b54895755488","pins":[["invariants-and-universality/lean/preserved-codex/11122-signed-pattern-reader/src/IU11122InverseRatio.lean","43a2ab083f6a670b2b2a6daee9cd10bc5c3b8e6d"],["invariants-and-universality/lean/preserved-codex/11122-signed-pattern-reader/src/IU11122SignedBoundary.lean","fd51429d05d7a7218947a44b4178912ae6030eaf"],["invariants-and-universality/lean/preserved-codex/11122-signed-pattern-reader/src/IU11122SignedDecoder.lean","2ac6b2fb094249df59bf94768ae0e9d072798cb4"],["invariants-and-universality/lean/preserved-codex/11122-signed-pattern-reader/src/IU11122SignedGraph.lean","43b970796ed588fc21ea491bd68ec80b83e24089"],["invariants-and-universality/lean/preserved-codex/11122-signed-pattern-reader/src/IU11122SignedIsomorphism.lean","4da0334056d9291f9339ba2e37481f1382863a2f"],["invariants-and-universality/lean/preserved-codex/11122-signed-pattern-reader/src/IU11122SignedMaps.lean","ef3e067bdca2c1e5efd23cf80a66a3812bc9c9f5"],["invariants-and-universality/lean/preserved-codex/11122-signed-pattern-reader/src/IU11122SignedName.lean","21b0b07d79ee90c8855bf45f298121230925e389"],["invariants-and-universality/lean/preserved-codex/11122-signed-pattern-reader/src/IU11122SignedOrder.lean","5a7cfe43f3b45578544d50f082afea3a59173373"],["invariants-and-universality/lean/preserved-codex/11122-signed-pattern-reader/src/IU11122SignedRat.lean","71e56e8940160f091133dbd8050ae12a1b94aa30"],["invariants-and-universality/lean/preserved-codex/11122-signed-pattern-reader/src/IU11122SignedReadout.lean","5241c90e3a476c8601f84c7924f5b63bac697303"],["invariants-and-universality/lean/preserved-codex/11122-signed-pattern-reader/src/IU11122SignedTransport.lean","15b0e3f1661057e93dc3ae8b6bf8e52733198caa"],["invariants-and-universality/lean/preserved-codex/11122-signed-pattern-reader/src/IU11122StrictNegative.lean","481c9d342d7d0f7f8aa9b22404ae4bedb91877c2"]]}
latest={"chart":["700caccd49738ec55ec64a7bc64d3e31519dbad6","invariants-and-universality/lean/preserved-codex/11122-real-graph-reader/src",{"invariants-and-universality/lean/preserved-codex/11122-real-graph-reader/src/IU11122Addresses.lean":"7233d8af5b676faea9ee42f5c2f20df907083c4e","invariants-and-universality/lean/preserved-codex/11122-real-graph-reader/src/IU11122CantorBorel.lean":"61e6fd24580efc6dff9cafda64d557639679bf16","invariants-and-universality/lean/preserved-codex/11122-real-graph-reader/src/IU11122ChartDecoder.lean":"289e2f0ea828d36b3fe713edeccb3574407db0e3","invariants-and-universality/lean/preserved-codex/11122-real-graph-reader/src/IU11122ChartRays.lean":"62d10a831b8b648f0b2c08e089dc8b03484cae93","invariants-and-universality/lean/preserved-codex/11122-real-graph-reader/src/IU11122CheckedChart.lean":"aa09732fea3198184b12a1885317fc593d87c8b3","invariants-and-universality/lean/preserved-codex/11122-real-graph-reader/src/IU11122CheckedPair.lean":"b83cefba847d0f54d14563e2bf1cf849e330879a","invariants-and-universality/lean/preserved-codex/11122-real-graph-reader/src/IU11122CheckedRoster.lean":"d1a3cb9fcbc31901ff90b4bfcbc68e54713f11bd","invariants-and-universality/lean/preserved-codex/11122-real-graph-reader/src/IU11122CheckedSymbols.lean":"e878861906d0fe48c0e528a0f6f98f5648951810","invariants-and-universality/lean/preserved-codex/11122-real-graph-reader/src/IU11122ClosedChart.lean":"e18f75f7852a482141e3d60dcf3f246e6b2567f1","invariants-and-universality/lean/preserved-codex/11122-real-graph-reader/src/IU11122ImageBorel.lean":"d85d95905f4b36c4b3f1ef58ed0395a6ded55f1d","invariants-and-universality/lean/preserved-codex/11122-real-graph-reader/src/IU11122NamedRealCode.lean":"5c2dc32b47faf34f6c19e432136e5790bc0597a2","invariants-and-universality/lean/preserved-codex/11122-real-graph-reader/src/IU11122NestedBands.lean":"72eff0c7e02cb1d6304447e0bc3016d89dc3fe84","invariants-and-universality/lean/preserved-codex/11122-real-graph-reader/src/IU11122PairBorel.lean":"43135d1efdcf9816a2367624ff7e3a454b86091d","invariants-and-universality/lean/preserved-codex/11122-real-graph-reader/src/IU11122PairInverse.lean":"a23ca16dbeccccc9eb41abceecf99201dea1ccd7","invariants-and-universality/lean/preserved-codex/11122-real-graph-reader/src/IU11122QuadCut.lean":"172815d3154bd63c731ce5bffc7dfcfcfd5dd19c","invariants-and-universality/lean/preserved-codex/11122-real-graph-reader/src/IU11122QuadGrid.lean":"9db74b3aebf4bcb226f1a8323720e4fa7c5353d9","invariants-and-universality/lean/preserved-codex/11122-real-graph-reader/src/IU11122QuadState.lean":"ab73d6a332c528a95237302795d945dccf29bb8f","invariants-and-universality/lean/preserved-codex/11122-real-graph-reader/src/IU11122RealCoordinates.lean":"89770a8ef9ee81c223690cf5baf7801133de7dcc","invariants-and-universality/lean/preserved-codex/11122-real-graph-reader/src/IU11122RealGraphReader.lean":"08b24fa521c680898948b82ebfb51f8c4fd3f262","invariants-and-universality/lean/preserved-codex/11122-real-graph-reader/src/IU11122SignedChart.lean":"68c64d07abfc1e6a46ef78fda1e8e51bc6960401","invariants-and-universality/lean/preserved-codex/11122-real-graph-reader/src/IU11122SignedRange.lean":"b3b6b916ef132f51b890540d82d7777f3ced3d0b","invariants-and-universality/lean/preserved-codex/11122-real-graph-reader/src/IU11122Survivors.lean":"e4d6e26f469d91c5dc90a0f9f29932f69b01faa2","invariants-and-universality/lean/preserved-codex/11122-real-graph-reader/src/IU11122SymbolBits.lean":"de7a447b2b5d3a5d29441d76efce16576d950f17","invariants-and-universality/lean/preserved-codex/11122-real-graph-reader/src/IU11122SymbolChart.lean":"24aef924ee6f71277f331fed14a429352b8e409d","invariants-and-universality/lean/preserved-codex/11122-real-graph-reader/src/IU11122SymbolRoster.lean":"1439190048830d2a7eaeae3ce4fa9a964e706ed8","invariants-and-universality/lean/preserved-codex/11122-real-graph-reader/src/IU11122TaggedRecord.lean":"9a577e0981c957197a5e3e7a6af217fbffebd0ad"}],"serial":["4dd5e91cc2a49c602e095014f20376624e161644","invariants-and-universality/lean/preserved-codex/11122-joint-readout/src",{"invariants-and-universality/lean/preserved-codex/11122-joint-readout/src/IU11122BitStream.lean":"57365a9a7efc5f2124f08909b9396ee0e273b1ec","invariants-and-universality/lean/preserved-codex/11122-joint-readout/src/IU11122BorelRays.lean":"3b6e2e2d7b06a56d50567c29fbee91c1a1ffa4a2","invariants-and-universality/lean/preserved-codex/11122-joint-readout/src/IU11122BorelTests.lean":"7f6330f065cc0eba640e0e666505c9d58aa9afc5","invariants-and-universality/lean/preserved-codex/11122-joint-readout/src/IU11122Cauchy.lean":"858c8e4ea64481f5ac96cf041828fad21b1a0d1f","invariants-and-universality/lean/preserved-codex/11122-joint-readout/src/IU11122CodeFamily.lean":"b45e1136e2e55e59aca3132ce0ba4bd8023c3412","invariants-and-universality/lean/preserved-codex/11122-joint-readout/src/IU11122CountableAlphabet.lean":"526eb02cfbf8850277c1e4d3d6cfc57f7bc1c5ab","invariants-and-universality/lean/preserved-codex/11122-joint-readout/src/IU11122Evaluator.lean":"d8704389730d1fa5d68daa4e0491b78d2a78559d","invariants-and-universality/lean/preserved-codex/11122-joint-readout/src/IU11122FactorRule.lean":"75099a6f34b0f6b5826ff65ed10994b06d82c9ec","invariants-and-universality/lean/preserved-codex/11122-joint-readout/src/IU11122FamilyRead.lean":"9e27b8ecd8c0be334664c58bc64883df517d0a3e","invariants-and-universality/lean/preserved-codex/11122-joint-readout/src/IU11122Flatten.lean":"20ab309efdc9a82ec47a4499ae0ceb58668ba19e","invariants-and-universality/lean/preserved-codex/11122-joint-readout/src/IU11122FunctionValues.lean":"f76af5bfc199d1771491ff3c7f8945f43d48e0a7","invariants-and-universality/lean/preserved-codex/11122-joint-readout/src/IU11122GapCriterion.lean":"4e05553163693f72da02ff578e33e87bb9aadf74","invariants-and-universality/lean/preserved-codex/11122-joint-readout/src/IU11122GroundCertificates.lean":"600c997d4c8bd87314437b98b35b57697f4e7a02","invariants-and-universality/lean/preserved-codex/11122-joint-readout/src/IU11122GroupNames.lean":"1b3a2c34784d328bf5f9c11747d4b05830ff3c71","invariants-and-universality/lean/preserved-codex/11122-joint-readout/src/IU11122InternalEvents.lean":"92b889f128201834680487c33090e1dfa9fa7fe7","invariants-and-universality/lean/preserved-codex/11122-joint-readout/src/IU11122JointReadout.lean":"38f0bd06db351879e80f60e282b28c0b4063cd9e","invariants-and-universality/lean/preserved-codex/11122-joint-readout/src/IU11122Lexicon.lean":"381187054a10b447ef03e3604b129d6aa3d8fdc2","invariants-and-universality/lean/preserved-codex/11122-joint-readout/src/IU11122Lookup.lean":"a88b7e87b583d1dbd79fefaca2af732eb94e4e65","invariants-and-universality/lean/preserved-codex/11122-joint-readout/src/IU11122Neighborhoods.lean":"8bdd855fb322203ea3cddc7e7820e00e1c96be01","invariants-and-universality/lean/preserved-codex/11122-joint-readout/src/IU11122ProductTopology.lean":"57d1123235bb2467a814000cca895f6d87f4eaa8","invariants-and-universality/lean/preserved-codex/11122-joint-readout/src/IU11122ReadOffsets.lean":"a83c270c969311e4ea589a2202d878606e32eb33","invariants-and-universality/lean/preserved-codex/11122-joint-readout/src/IU11122RealGraphs.lean":"6df35cfccf063998693775b1db74ea2c7ae0761a","invariants-and-universality/lean/preserved-codex/11122-joint-readout/src/IU11122Roster.lean":"5740246f36da888905414a1a0de990e3573c5924","invariants-and-universality/lean/preserved-codex/11122-joint-readout/src/IU11122RowsRule.lean":"b828dae3fd49d0ecb146988acfb022627b02ea55","invariants-and-universality/lean/preserved-codex/11122-joint-readout/src/IU11122Serialize.lean":"bc8c347268bbdfff2819c795d0e1d796d2b8d923","invariants-and-universality/lean/preserved-codex/11122-joint-readout/src/IU11122TotalReader.lean":"1e3fd551e96c2cd44aed2e9e974e616ebc035822"}]}
deps={}
inputs=[]
public=table(orig/'SOURCE-DELIVERY.tsv')
assert len(public)==167
for i,r in enumerate(oldInputs+oldReader):
 n=r['module']
 if i<167:
  role='public';idx=i+1
  ref=public[i]
  commit='f2149fde8fb17c52854a8a7169f143dd91a0eb07'
  path=ref['published_source']
  assert r['role']==role and r['upstream']==path and r['commit']==commit
  assert [n,r['git_blob'],r['sha256'],r['object_sha256']]==[ref[k] for k in ['module','git_blob','source_sha256','original_olean_sha256']]
  base=orig
 elif i<171:
  role='CutBank';idx=i-166;base=orig
  assert r['role']==role
  commit='9ebc62255c7a109d890869daf6647680d58971f2'
  path='invariants-and-universality/lean/preserved-codex/11122-fixed-condition-cut-bank/src/'+n+'.lean'
 elif i<190:
  role='PatternReader';idx=i-170;base=Path('original-workspace/approx')
  assert r['role']==role
  commit='052a8760a2de3c14d9523ef2d5706efcf780f786'
  path='invariants-and-universality/lean/preserved-codex/11122-finite-pattern-reader/src/'+n+'.lean'
 elif i<202:
  role='SignedReadout';idx=i-189;base=Path('original-workspace/signed')
  assert r['role']==role
  commit='fdbf43eda08dba273ab8d982e185b54895755488'
  path='invariants-and-universality/lean/preserved-codex/11122-signed-pattern-reader/src/'+n+'.lean'
  assert signed['ref']==commit and dict(signed['pins'])[path]==r['git_blob']
 else:
  if i<228:
   role='JointReadout';idx=i-201;base=Path('original-workspace/serial')
   assert r['role']==role
  else:
   role='RealGraphReader';idx=i-227;base=prior
  commit,folder,blobs=latest[base.name]
  path=folder+'/'+n+'.lean'
  assert blobs[path]==r['git_blob']
 assert idx==int(r['order']) and n not in deps,n
 src=base/('providers' if role=='public' else 'src')/(n+'.lean')
 obj=base/'obj'/(n+'.olean')
 assert base/r['source']==src and base/r['object']==obj
 assert meta(src)==saved(r) and meta(obj)==saved(r,'object_')
 if n in expected:assert r['git_blob']==expected[n]
 ds=imports(src)
 assert ','.join(ds)==r['direct_imports'] and all(k in deps or k.startswith('Mathlib.') for k in ds),n
 deps[n]=ds
 inputs.append((role,idx,n,commit,path,src,*meta(src),obj,*meta(obj),','.join(ds)))
assert all(n in deps for n in expected)
modules=Path('modules.txt').read_text().splitlines()
assert len(modules)==len(set(modules))==20
assert {p.stem for p in Path('src').glob('*.lean')}=={p.stem for p in Path('obj').glob('*.olean')}==set(modules)
new=[]
for idx,n in enumerate(modules,1):
 src=Path('src')/(n+'.lean');obj=Path('obj')/(n+'.olean')
 b=src.read_bytes()
 assert b.endswith(b'\n') and b'\r' not in b
 assert not re.search(r'\b(sorry|admit|axiom|unsafe|opaque|sorryAx|implemented_by|native_decide)\b',b.decode())
 ds=imports(src)
 assert n not in deps and ds==[modules[idx-2] if idx>1 else 'IU11122RealGraphReader']
 deps[n]=ds
 strict=(rc/(n+'-strict.receipt')).read_text()
 kernel=(rc/(n+'-kernel.receipt')).read_text()
 assert strict.startswith('command lean '+' '.join(flags)+' -R src -o '+str(obj)+' '+str(src)+' ')
 assert strict.endswith('input '+str(src)+' '+meta(src)[1]+'\nexit 0\noutput '+str(obj)+' '+meta(obj)[1]+'\n')
 assert kernel.startswith('command leanchecker -v '+n+' ') and kernel.endswith('input '+str(obj)+' '+meta(obj)[1]+'\nreplaying '+n+'\nexit 0\n')
 new.append((idx,n,src,*meta(src),obj,*meta(obj),','.join(ds)))
assert sum(int(r[3]) for r in new)==84304
assert new[-1][5]=='896bbdbcdb0f425f7a6b7c070112a7e4bb20d44c'
seen=set()
def trace(n):
 if n in seen or n not in deps:return
 seen.add(n)
 for i in deps[n]:trace(i)
trace(modules[-1])
ordered=[n for n in deps if n in seen]
assert ordered==(prior/rc/'order.txt').read_text().splitlines()+modules and len(ordered)==268
(rc/'order.txt').write_text(''.join(n+'\n' for n in ordered))
tail='source bytes sha256 git_blob object object_bytes object_sha256 object_git_blob direct_imports'
emit('new.tsv','order module '+tail,new)
emit('inputs.tsv','role order module commit upstream '+tail+' reachable',[(*row,int(row[2] in seen)) for row in inputs])
exports=table(rc/'exports.tsv')
assert len(exports)==len(set(r['name'] for r in exports))==155
assert Counter(r['kind'] for r in exports)=={'theorem':105,'constructor':2,'projection':17,'structure':2,'def':29}
axset=set()
for typ in ['heads','axioms']:
 inp=rc/(typ+'.stdin')
 output=(rc/(typ+'.receipt')).read_text()
 assert all(k in output for k in [*flags,meta(inp)[1],new[-1][8]]) and output.endswith('exit 0\n')
 for r in exports:
  d=r['name']
  if typ=='axioms':
   assert '#print axioms '+d+'\n' in inp.read_text()
   ax=r['axioms'].split(',') if r['axioms']!='-' else []
   axset.update(ax)
   assert "'"+d+"' "+('depends on axioms: ['+', '.join(ax)+']' if ax else 'does not depend on any axioms') in output.splitlines()
  elif r['kind'] in ['theorem','def','structure']:
   source=Path('src',r['module']+'.lean').read_text().splitlines()
   assert source[int(r['line'])-1].startswith(r['kind']+' '+d.removeprefix('IU11122.'))
   assert d in output
assert axset=={'propext','Classical.choice','Quot.sound'}
specific=(rc/'endpoint.receipt').read_text()
assert all(k in specific for k in [*flags,meta(rc/'endpoint.stdin')[1],new[-1][8]])
assert "'IU11122.binary_dyadic_pushforward' depends on axioms: [propext, Classical.choice, Quot.sound]" in specific
assert 'IU11122.BinaryPushforward V j x b μ d S c F ν' in specific
for p in rc.glob('*.receipt'):
 data=p.read_text()
 assert 'exit 0\n' in data and 'warning:' not in data and 'error:' not in data,p
 assert 'LEAN_PATH original-workspace/binary/obj:original-workspace/chart/obj:original-workspace/serial/obj:original-workspace/signed/obj:original-workspace/approx/obj:original-workspace/reader/obj:' in data,p
files=[Path(k) for k in ('modules.txt','check.py','export.py','inventory.py','CROSSWALK.md')]
files+=sorted(p for d in ['src','obj','receipt'] for p in Path(d).iterdir() if p!=rc/'manifest.tsv')
emit('manifest.tsv',header,[(p,*meta(p)) for p in files])
print('files',len(files),'new sources',len(new),'bytes',sum(int(r[3]) for r in new),'inputs',len(inputs),'closure',len(ordered),'exports',len(exports))
