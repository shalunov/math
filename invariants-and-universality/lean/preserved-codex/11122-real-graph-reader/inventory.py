"""Read-only verification of preceding inputs and the current source/receipt bytes.
Only the real chart checkpoint's own inventories are written."""
from pathlib import Path
import hashlib, re, csv, shutil
from collections import Counter
from check import flags
prior=Path('original-workspace/serial')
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
 ('manifest.tsv','04ec0314cde43fa1e6e5539aac703134baa5e081dea4c5f913b83680147340d1'),
 ('new.tsv','80c500c216a7101750376c9871e301a1c2cf1cd614b00e364ff9c736cd6c9c01'),
 ('inputs.tsv','83a974fab1c3f46119f40aac3c4a13ad4d772156ff9444d61d998cef4757c9be'),
 ('axioms.receipt','e3d1f408bc83a1c9afe0eebef9364084c5309bec7a6db62a6c2da3e24ac0768a')]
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
assert len(oldReader)==26 and len(oldInputs)==202
assert sum(int(r['bytes']) for r in oldReader)==108522
expected={
 'IU11122JointReadout':'38f0bd06db351879e80f60e282b28c0b4063cd9e',
 'IU11122Dyadic':'cd67f3966eedeb76c401188cf2f65e57a7736fc4',
 'IU11121Language':'f45a52f9f6c2ff7a157cbc0d93289c3f3def2371',
 'IU11121Subsets':'7d04485b68ef5f88c7ccec147abaf76bd6ca3391',
 'IU11121GenuineProduct':'8a141bd4bbf86d55953dc3f0b0d6c75cc5934b3a',
 'IU11122CutBank':'9dd3e73a290cf077dee860524db572bd7f707be3',
 'IU11122SignedReadout':'5241c90e3a476c8601f84c7924f5b63bac697303',
 'IU11122PatternReader':'08de7b0144660837743cf0db6993e1381af6a915'}
signed={"ref":"fdbf43eda08dba273ab8d982e185b54895755488","pins":[["invariants-and-universality/lean/preserved-codex/11122-signed-pattern-reader/src/IU11122InverseRatio.lean","43a2ab083f6a670b2b2a6daee9cd10bc5c3b8e6d"],["invariants-and-universality/lean/preserved-codex/11122-signed-pattern-reader/src/IU11122SignedBoundary.lean","fd51429d05d7a7218947a44b4178912ae6030eaf"],["invariants-and-universality/lean/preserved-codex/11122-signed-pattern-reader/src/IU11122SignedDecoder.lean","2ac6b2fb094249df59bf94768ae0e9d072798cb4"],["invariants-and-universality/lean/preserved-codex/11122-signed-pattern-reader/src/IU11122SignedGraph.lean","43b970796ed588fc21ea491bd68ec80b83e24089"],["invariants-and-universality/lean/preserved-codex/11122-signed-pattern-reader/src/IU11122SignedIsomorphism.lean","4da0334056d9291f9339ba2e37481f1382863a2f"],["invariants-and-universality/lean/preserved-codex/11122-signed-pattern-reader/src/IU11122SignedMaps.lean","ef3e067bdca2c1e5efd23cf80a66a3812bc9c9f5"],["invariants-and-universality/lean/preserved-codex/11122-signed-pattern-reader/src/IU11122SignedName.lean","21b0b07d79ee90c8855bf45f298121230925e389"],["invariants-and-universality/lean/preserved-codex/11122-signed-pattern-reader/src/IU11122SignedOrder.lean","5a7cfe43f3b45578544d50f082afea3a59173373"],["invariants-and-universality/lean/preserved-codex/11122-signed-pattern-reader/src/IU11122SignedRat.lean","71e56e8940160f091133dbd8050ae12a1b94aa30"],["invariants-and-universality/lean/preserved-codex/11122-signed-pattern-reader/src/IU11122SignedReadout.lean","5241c90e3a476c8601f84c7924f5b63bac697303"],["invariants-and-universality/lean/preserved-codex/11122-signed-pattern-reader/src/IU11122SignedTransport.lean","15b0e3f1661057e93dc3ae8b6bf8e52733198caa"],["invariants-and-universality/lean/preserved-codex/11122-signed-pattern-reader/src/IU11122StrictNegative.lean","481c9d342d7d0f7f8aa9b22404ae4bedb91877c2"]]}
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
  role='JointReadout';idx=i-201;base=prior
  commit='-';path='-'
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
assert len(modules)==len(set(modules))==26
assert {p.stem for p in Path('src').glob('*.lean')}=={p.stem for p in Path('obj').glob('*.olean')}==set(modules)
new=[]
for idx,n in enumerate(modules,1):
 src=Path('src')/(n+'.lean');obj=Path('obj')/(n+'.olean')
 b=src.read_bytes()
 assert b.endswith(b'\n') and b'\r' not in b
 assert not re.search(r'\b(sorry|admit|axiom|unsafe|opaque|sorryAx|implemented_by|native_decide)\b',b.decode())
 ds=imports(src)
 assert n not in deps and ds==[modules[idx-2] if idx>1 else 'IU11122JointReadout']
 deps[n]=ds
 strict=(rc/(n+'-strict.receipt')).read_text()
 kernel=(rc/(n+'-kernel.receipt')).read_text()
 assert strict.startswith('command lean '+' '.join(flags)+' -R src -o '+str(obj)+' '+str(src)+' ')
 assert strict.endswith('input '+str(src)+' '+meta(src)[1]+'\nexit 0\noutput '+str(obj)+' '+meta(obj)[1]+'\n')
 assert kernel.startswith('command leanchecker -v '+n+' ') and kernel.endswith('input '+str(obj)+' '+meta(obj)[1]+'\nreplaying '+n+'\nexit 0\n')
 new.append((idx,n,src,*meta(src),obj,*meta(obj),','.join(ds)))
assert sum(int(r[3]) for r in new)==110593
assert new[-1][5]=='08b24fa521c680898948b82ebfb51f8c4fd3f262'
seen=set()
def trace(n):
 if n in seen or n not in deps:return
 seen.add(n)
 for i in deps[n]:trace(i)
trace(modules[-1])
ordered=[n for n in deps if n in seen]
assert ordered==(prior/rc/'order.txt').read_text().splitlines()+modules and len(ordered)==248
(rc/'order.txt').write_text(''.join(n+'\n' for n in ordered))
tail='source bytes sha256 git_blob object object_bytes object_sha256 object_git_blob direct_imports'
emit('new.tsv','order module '+tail,new)
emit('inputs.tsv','role order module commit upstream '+tail+' reachable',[(*row,int(row[2] in seen)) for row in inputs])
exports=table(rc/'exports.tsv')
assert len(exports)==len(set(r['name'] for r in exports))==203
assert Counter(r['kind'] for r in exports)=={'theorem':142,'constructor':2,'projection':15,'structure':2,'def':42}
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
assert "'IU11122.real_graph_reader' depends on axioms: [propext, Classical.choice, Quot.sound]" in specific
assert 'IU11122.RealReadout fair P g X z J L W C N O Z τ' in specific
for p in rc.glob('*.receipt'):
 data=p.read_text()
 assert 'exit 0\n' in data and 'warning:' not in data and 'error:' not in data,p
 assert 'LEAN_PATH original-workspace/chart/obj:original-workspace/serial/obj:original-workspace/signed/obj:original-workspace/approx/obj:original-workspace/reader/obj:' in data,p
files=[Path(k) for k in ('modules.txt','check.py','export.py','inventory.py','CROSSWALK.md')]
files+=sorted(p for d in ['src','obj','receipt'] for p in Path(d).iterdir() if p!=rc/'manifest.tsv')
emit('manifest.tsv',header,[(p,*meta(p)) for p in files])
print('files',len(files),'new sources',len(new),'bytes',sum(int(r[3]) for r in new),'inputs',len(inputs),'closure',len(ordered),'exports',len(exports))
