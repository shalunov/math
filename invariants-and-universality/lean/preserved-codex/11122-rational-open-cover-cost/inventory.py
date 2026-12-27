"""Verify unchanged predecessors and bind the checked rational open-cover price delta."""
import csv, hashlib, os, re, shutil
from pathlib import Path
from check import flags

base = Path('original-workspace/rational')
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
 'manifest.tsv':'d814f50780631b3dafbd0aa5838126f63082dd9ec4b0baf67c2acac524375257',
 'new.tsv':'1743264eb72b31a34780390bc26fba7a98b43fa6a1f4a7cd47689b700163b00c',
 'inputs.tsv':'4c918c7ff4f83947cdba7bd22cb73ed8be14f4afb78e3bc4695b7e286c5f6ff8',
 'order.txt':'9f7fe8d365dd1a13867044649cb20af8de75ce6c4e50b6b87b5cbea6f42a23f8',
 'frozen.tsv':'180fe7e093dabe3ad9260a27de3e647068a1a125f94d394c96f45f259ee1c1af',
 'axioms.receipt':'b6f3b69d3937e3843f4b24745409e240bc8fa8d0d526a4ccebc77a72eb426eb5'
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
rational=read(base/rc/'new.tsv')
assert (len(providers),len(rational))==(274,4)
assert providers[-1]['git_blob']=='896bbdbcdb0f425f7a6b7c070112a7e4bb20d44c'
assert sum(int(r['bytes']) for r in rational)==11485
assert rational[-1]['git_blob']=='f4849e42dd41ffe3c623fdb8646674f4ba9cf1c6'
assert rational[-2]['git_blob']=='11761429f7fcf55c05f0edeccf14dad9a9dc56ca'
binary_commit='4ee6b05696366ec3958f7391803edf02a6e75ec9'
binary_pins={
  "invariants-and-universality/lean/preserved-codex/11122-binary-dyadic-pushforward/src/IU11122BinaryBands.lean": "eed1de4bcf23843d5802f033067e88116b854cca",
  "invariants-and-universality/lean/preserved-codex/11122-binary-dyadic-pushforward/src/IU11122BinaryBorel.lean": "5a79d3a7ec37c9aff241a31d4b460758739691d5",
  "invariants-and-universality/lean/preserved-codex/11122-binary-dyadic-pushforward/src/IU11122BinaryEndpoints.lean": "14b0334e925ba6ed3965ff101bb53a8d53369ec6",
  "invariants-and-universality/lean/preserved-codex/11122-binary-dyadic-pushforward/src/IU11122BinaryPrefix.lean": "ba307113dacfd027f3593855df4ad1d6239e8efd",
  "invariants-and-universality/lean/preserved-codex/11122-binary-dyadic-pushforward/src/IU11122BinaryPushforward.lean": "896bbdbcdb0f425f7a6b7c070112a7e4bb20d44c",
  "invariants-and-universality/lean/preserved-codex/11122-binary-dyadic-pushforward/src/IU11122BinaryRays.lean": "b1aa17853f8870267fa8d5248eefecb5fee821c2",
  "invariants-and-universality/lean/preserved-codex/11122-binary-dyadic-pushforward/src/IU11122BinaryRun.lean": "1be9f889f5a8a673a0d3e4de2f26ba68942671f6",
  "invariants-and-universality/lean/preserved-codex/11122-binary-dyadic-pushforward/src/IU11122BinaryValue.lean": "48517953bb48390617e2a9d4abcd113fa046dd01",
  "invariants-and-universality/lean/preserved-codex/11122-binary-dyadic-pushforward/src/IU11122BitBranches.lean": "341dbff682f35abdb2b1320fc7900b7a41ea003f",
  "invariants-and-universality/lean/preserved-codex/11122-binary-dyadic-pushforward/src/IU11122BranchMass.lean": "7d92a2c8e95d5969fec24b94a6ff0eaf05b4f133",
  "invariants-and-universality/lean/preserved-codex/11122-binary-dyadic-pushforward/src/IU11122BranchNull.lean": "c8307bfe5327c1f23066af06f9be79bb713cd16b",
  "invariants-and-universality/lean/preserved-codex/11122-binary-dyadic-pushforward/src/IU11122CellMass.lean": "9a51420ba347a94f0d0f7916a5afb9e0bd49ad5f",
  "invariants-and-universality/lean/preserved-codex/11122-binary-dyadic-pushforward/src/IU11122DyadicAtoms.lean": "a765d8ef116cfa88c1e2b5076eac0acc22a2fd32",
  "invariants-and-universality/lean/preserved-codex/11122-binary-dyadic-pushforward/src/IU11122DyadicCell.lean": "191bcbaa4a30d6b60f40054d836d60ad5a6b188c",
  "invariants-and-universality/lean/preserved-codex/11122-binary-dyadic-pushforward/src/IU11122DyadicCodes.lean": "3bfe9e9b9d13b6982048d7a0568eec689101d7d1",
  "invariants-and-universality/lean/preserved-codex/11122-binary-dyadic-pushforward/src/IU11122DyadicCumulative.lean": "095dced59a1838edd63f6a4c2ce8eddae0fa3226",
  "invariants-and-universality/lean/preserved-codex/11122-binary-dyadic-pushforward/src/IU11122DyadicDistribution.lean": "0709c1fc5d5444368dc38943894e81a314b0f5f6",
  "invariants-and-universality/lean/preserved-codex/11122-binary-dyadic-pushforward/src/IU11122EveryPrefix.lean": "48e2fd975f464a83f2355364aa904816481fc386",
  "invariants-and-universality/lean/preserved-codex/11122-binary-dyadic-pushforward/src/IU11122LowerTail.lean": "2875f9d760bebd7a17ab9235b1c5a750fd284fc7",
  "invariants-and-universality/lean/preserved-codex/11122-binary-dyadic-pushforward/src/IU11122UpperTail.lean": "5453243a2fab91211322a4d5f7e746adeb339678"
}
deps={}
def imports(n,p):
    ds=re.findall(r'^(?:(?:public|meta|private) )*import (?:all )?([.\w]+)',p.read_text(),re.M)
    assert n not in deps and all(i in deps or i.startswith('Mathlib.') for i in ds),n
    deps[n]=ds
    return ','.join(ds)
inputs=[]
for r in providers+rational:
    n=r['module']
    src=base/r['source']
    obj=base/r['object']
    assert (src.name,obj.name)==(n+'.lean',n+'.olean')
    assert meta(src)==saved(r) and meta(obj)==saved(r,'object_')
    ds=imports(n,src)
    assert ds==r['direct_imports']
    if 'role' in r:
        role,commit,path=r['role'],r['commit'],r['upstream']
        if role=='BinaryPushforward':
            commit=binary_commit
            path='invariants-and-universality/lean/preserved-codex/11122-binary-dyadic-pushforward/'+path
            assert binary_pins[path]==r['git_blob']
        assert len(commit)==40 and path.startswith('invariants-and-universality/lean/')
    else:
        role,commit,path='RationalPushforward','',r['source']
    inputs.append((role,r['order'],n,commit,path,src,*meta(src),obj,*meta(obj),ds))
modules=Path('modules.txt').read_text().splitlines()
assert len(modules)==len(set(modules))==8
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
    assert ds==(modules[i-1] if i else 'IU11122RationalPushforward')+(',IU11121PartialSums' if i==2 else '')
    for lineno,line in enumerate(data.decode().splitlines(),1):
        if line.startswith('theorem '):names.append((n,str(lineno),'IU11122.'+line.split()[1]))
    strict=(rc/(n+'-strict.receipt')).read_text()
    kernel=(rc/(n+'-kernel.receipt')).read_text()
    assert strict.startswith('command lean '+' '.join(flags)+' -R src -o '+str(obj)+' '+str(src)+' ')
    assert strict.endswith('input '+str(src)+' '+meta(src)[1]+'\nexit 0\noutput '+str(obj)+' '+meta(obj)[1]+'\n')
    assert kernel.startswith('command leanchecker -v '+n+' ') and kernel.endswith('input '+str(obj)+' '+meta(obj)[1]+'\nreplaying '+n+'\nexit 0\n')
    new.append((i+1,n,src,*meta(src),obj,*meta(obj),ds))
assert sum(int(r[3]) for r in new)==31790
assert new[-1][5]=='6a5631119b86c04017e2c5f2383dc9fb2d7ec2fe'
seen=set()
def trace(n):
    if n in seen or n not in deps:return
    seen.add(n)
    for i in deps[n]:trace(i)
trace(modules[-1])
ordered=[n for n in deps if n in seen]
added=['IU11121IndexedStep','IU11121PartialSums']
assert len(ordered)==282 and [n for n in ordered if n not in added]==(base/rc/'order.txt').read_text().splitlines()+modules
assert [r['module'] for r in providers if int(r['reachable'])!=int(r['module'] in seen)]==added
(rc/'order.txt').write_text(''.join(n+'\n' for n in ordered))
tail='source bytes sha256 git_blob object object_bytes object_sha256 object_git_blob direct_imports'
emit('new.tsv','order module '+tail,new)
emit('inputs.tsv','role order module commit upstream '+tail+' reachable',[(*row,int(row[2] in seen)) for row in inputs])
exports=read(rc/'exports.tsv')
assert len(exports)==len(set(r['name'] for r in exports))==79
assert names==[(r['module'],r['line'],r['name']) for r in exports if r['kind']=='theorem']
from collections import Counter
assert Counter(r['kind'] for r in exports)=={'theorem':47,'def':20,'structure':1,'constructor':1,'projection':10}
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
for k in ['IU11122.BinaryPushforward V j x b μ d S c F ν','IU11122.rational_open_cover_cost',
          'IU11122.binary_open_prices','IU11122.RationalOpenPrices V x b μ S c F ν U K H T G',
          'IU11122.RawOpenPrice','IU11122.PriceTest','IU11121.ProductSpace.Totals',
          "'IU11122.rational_open_cover_cost' depends on axioms: [propext, Classical.choice, Quot.sound]"]:
    assert k in specific,k
expectedPath='original-workspace/openprice/obj:'+(base/rc/'lean-version.receipt').read_text().splitlines()[1].split(' ',1)[1]
assert os.environ['LEAN_PATH']==expectedPath
for p in rc.glob('*.receipt'):
    data=p.read_text()
    assert 'exit 0\n' in data and 'warning:' not in data and 'error:' not in data,p
    assert 'LEAN_PATH '+expectedPath+'\n' in data,p
files=[Path(k) for k in ('modules.txt','check.py','export.py','inventory.py','CROSSWALK.md')]
files+=sorted(p for d in ['src','obj','receipt'] for p in Path(d).iterdir() if p!=rc/'manifest.tsv')
emit('manifest.tsv',header,[(p,*meta(p)) for p in files])
print('files',len(files),'new sources',len(new),'bytes',sum(int(r[3]) for r in new),'inputs',len(inputs),'closure',len(ordered),'exports',len(exports))

