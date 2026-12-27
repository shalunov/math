from pathlib import Path
import csv, hashlib, re, shutil
from collections import Counter
from check import flags
root=Path('original-workspace/reader')
rc=Path('receipt')
pin='f2149fde8fb17c52854a8a7169f143dd91a0eb07'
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
header='file bytes sha256 git_blob'
frozen=['receipt/manifest.tsv','receipt/new.tsv','receipt/providers.tsv','SOURCE-DELIVERY.tsv','receipt/order.txt','receipt/mathlib.receipt','receipt/stock.tsv','receipt/lean-version.receipt','env']
assert meta(root/frozen[0])[1]=='9349efd702322725538ecb5f38d9bbd7b5d578cf0e4024f524c51cf463da5b85'
assert meta(root/frozen[1])[1]=='d619fabecf46c265432e3f63f6c1aedf832cecb168546150a7b8e25b52bc34b3'
for row in table(root/frozen[0]):
 assert meta(root/row['file'])==tuple(row[k] for k in header.split()[1:]),row
for row in table(root/frozen[6]):
 p=Path(row['binary'])
 assert Path(shutil.which(p.name))==p
 assert meta(p)==tuple(row[k] for k in header.split()[1:])
assert '56a005855ea17e0b0958f73ec801ae140b0a1679' in (root/frozen[5]).read_text()
assert '4.35.0' in (rc/'lean-version.receipt').read_text()
emit('frozen.tsv',header,[(root/p,*meta(root/p)) for p in frozen])
deps={}
sources=table(root/frozen[3])
provider=table(root/frozen[2])
old=table(root/frozen[1])
assert len(provider)==len(sources)==167 and len(old)==4
inp=[]
for typ,rows in [('public',provider),('CutBank',old)]:
 for idx,row in enumerate(rows,1):
  pub=typ=='public'
  n=row['module']
  src=root/row['local' if pub else 'source']
  obj=root/row['object']
  assert int(row['order'])==idx and n not in deps and src.stem==obj.stem==n
  assert meta(src)==tuple(row[k] for k in header.split()[1:])
  assert meta(obj)==tuple(row['object_'+k] for k in header.split()[1:])
  if pub:
   ref=sources[idx-1]
   assert [n,row['upstream'],row['git_blob'],row['sha256'],row['object_sha256']]==[ref[k] for k in ('module','published_source','git_blob','source_sha256','original_olean_sha256')]
  ds=imports(src)
  assert all(k in deps or k.startswith('Mathlib.') for k in ds) and ','.join(ds)==row['direct_imports']
  deps[n]=ds
  inp.append((typ,idx,n,pin if pub else '-',row.get('upstream','-'),src,*meta(src),obj,*meta(obj),row['direct_imports']))
modules=Path('modules.txt').read_text().splitlines()
assert len(modules)==19 and len(set(modules))==19
assert {p.stem for p in Path('src').glob('*.lean')}=={p.stem for p in Path('obj').glob('*.olean')}==set(modules)
new=[]
for idx,n in enumerate(modules,1):
 src=Path('src')/(n+'.lean')
 obj=Path('obj')/(n+'.olean')
 b=src.read_bytes()
 assert b.endswith(b'\n') and b'\r' not in b
 assert not re.search(r'\b(sorry|admit|axiom|unsafe|opaque|sorryAx|implemented_by|native_decide)\b',b.decode())
 ds=imports(src)
 assert n not in deps and ds and all(k in deps for k in ds)
 deps[n]=ds
 strict=(rc/(n+'-strict.receipt')).read_text()
 kernel=(rc/(n+'-kernel.receipt')).read_text()
 assert all(a in strict for a in [*flags, 'input '+str(src)+' '+meta(src)[1],'output '+str(obj)+' '+meta(obj)[1],'exit 0\n'])
 assert kernel.startswith('command leanchecker -v '+n+' ') and kernel.endswith('input '+str(obj)+' '+meta(obj)[1]+'\nreplaying '+n+'\nexit 0\n')
 new.append((idx,n,src,*meta(src),obj,*meta(obj),','.join(ds)))
seen=set()
def trace(n):
 if n in seen or n not in deps:return
 seen.add(n)
 for i in deps[n]:trace(i)
trace(modules[-1])
ordered=[n for n in deps if n in seen]
assert ordered==(root/'receipt/order.txt').read_text().splitlines()+modules and len(ordered)==184
(rc/'order.txt').write_text(''.join(n+'\n' for n in ordered))
tail='source bytes sha256 git_blob object object_bytes object_sha256 object_git_blob direct_imports'
emit('new.tsv','order module '+tail,new)
emit('inputs.tsv','role order module commit upstream '+tail+' reachable',[(*row,int(row[2] in seen)) for row in inp])
exports=table(rc/'exports.tsv')
assert len(exports)==len(set(r['name'] for r in exports))==164
assert Counter(r['kind'] for r in exports)==Counter(theorem=105,constructor=4,projection=20,structure=4,**{'def':31})
for typ in ['heads','axioms']:
 inptext=rc/(typ+'.stdin')
 output=(rc/(typ+'.receipt')).read_text()
 assert all(k in output for k in [*flags,meta(inptext)[1],new[-1][8]]) and output.endswith('exit 0\n')
 for r in exports:
  d=r['name']
  if typ=='axioms':
   assert '#print axioms '+d+'\n' in inptext.read_text()
   ax=r['axioms'].split(',') if r['axioms']!='-' else []
   assert set(ax)<={'propext','Classical.choice','Quot.sound'}
   assert "'"+d+"' "+('depends on axioms: ['+', '.join(ax)+']' if ax else 'does not depend on any axioms') in output
  elif r['kind'] in ['theorem','def','structure']:
   source=Path('src',r['module']+'.lean').read_text().splitlines()
   assert source[int(r['line'])-1].startswith(r['kind']+' '+d.removeprefix('IU11122.').removeprefix('Dyadic.'))
   assert d in output
for p in rc.glob('*.receipt'):
 data=p.read_text()
 assert 'exit 0\n' in data and 'warning:' not in data and 'error:' not in data,p
files=[Path(k) for k in ('modules.txt','check.py','export.py','inventory.py','CROSSWALK.md')]
files+=sorted(p for d in ['src','obj','receipt'] for p in Path(d).iterdir() if p!=rc/'manifest.tsv')
emit('manifest.tsv',header,[(p,*meta(p)) for p in files])
print('files',len(files),'new sources',len(new),'bytes',sum(int(r[3]) for r in new),'closure',len(ordered),'exports',len(exports))
