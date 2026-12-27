from pathlib import Path
import hashlib,re,csv
def data(p):
 b=Path(p).read_bytes()
 return str(len(b)),hashlib.sha1(('blob %d\0'%len(b)).encode()+b).hexdigest(),hashlib.sha256(b).hexdigest()
def sha(p):
 return data(p)[2]
orders=list(csv.DictReader(open('public-source-pins.tsv'),delimiter='\t'))
done={'Init'}
with open('build-order.tsv','w') as out:
 print('module\trole\tfrom_archive_root\timports\tsource_bytes\tgit_blob\tsource_sha256\tlocal_object_sha256',file=out)
 for row in orders+[dict(module=m,mode='new') for m in Path('new-modules.txt').read_text().splitlines()]:
  m=row['module']
  parent={'existing':'../IU4103Proof','new':'src','dependency':'imports'}[row['mode']]
  p=Path(parent)/(m+'.lean')
  imp=re.findall(r'^import ([\w.]+)',p.read_text(),re.M)
  assert imp and set(imp)<=done and m not in done,(m,imp)
  done.add(m)
  fields=data(p)
  if 'git_blob' in row: assert fields[1]==row['git_blob']
  obj=Path('../IU4103Proof' if row['mode']=='existing' else 'obj')/(m+'.olean')
  print(m,row['mode'],p.resolve().relative_to(Path.cwd().parent),','.join(imp),*fields,sha(obj),sep='\t',file=out)
with open('native-results.tsv','w') as out:
 print('module\tsource_path\tsource_bytes\tsource_git\tsource_sha256\tobject_path\tobject_sha256\tstrict_log\tstrict_rc\tstrict_sha256\tkernel_log\tkernel_rc\tkernel_sha256',file=out)
 for m in Path('new-modules.txt').read_text().splitlines():
  src='src/'+m+'.lean'
  obj='obj/'+m+'.olean'
  row=[m,src,*data(src),obj,sha(obj)]
  for mode in ['strict','kernel']:
   log='logs/'+m+'.'+mode+'.log'
   text=Path(log).read_text()
   assert sha(src) in text and sha(obj) in text and text.endswith(m+' '+mode+' exit 0\n')
   row.extend([log,'0',sha(log)])
  print(*row,sep='\t',file=out)
with open('logs/axioms.log','w') as out:
 for l in Path('logs/IU4103NativeChecks.strict.log').read_text().splitlines():
  if l.startswith("'") and 'axioms' in l: print(l,file=out)
assert len(Path('logs/axioms.log').read_text().splitlines())==27
print(len(done)-1,'pinned modules including new sources')
