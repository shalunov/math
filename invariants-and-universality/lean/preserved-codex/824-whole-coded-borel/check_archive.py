"""Read-only offline check of the source delta and raw original audit results."""
import csv, hashlib, io, json, pathlib, re, sys, zipfile
assert __debug__
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\x00'+b).hexdigest()
def check(z):
 assert z.testzip() is None and len(set(z.namelist()))==len(z.namelist())
 assert all(not pathlib.PurePosixPath(n).is_absolute() and '..' not in pathlib.PurePosixPath(n).parts for n in z.namelist())
 digests={line[66:]:line[:64] for line in z.read('SHA256SUMS').decode().splitlines()}
 assert set(digests)==set(z.namelist())-{'SHA256SUMS'}
 for n,v in digests.items():assert sha(z.read(n))==v,n
 m=json.loads(z.read('audit/manifest.json'))
 for k,v in m['tables_sha256'].items():assert digests['audit/'+k]==v
 r='checked/receipts/'
 for k,v in m['receipts_sha256'].items():assert digests[r+k]==v
 rows={}
 for e in csv.DictReader(io.StringIO(z.read('audit/source-order.tsv').decode()),delimiter='\t'):
  n=e['module']
  assert n not in rows and all(x in rows for x in filter(None,e['imports'].split(','))),n
  rows[n]=e
 assert len(rows)==m['closure_size']==5172 and list(rows)[-1]==m['entry']=='CodedBorel824'
 got=[x['module'] for x in m['modules']]
 assert got==z.read('audit/new-order.txt').decode().splitlines()
 assert {n for n,y in rows.items() if y['package']=='delta'}==set(got)
 assert {f'src/{n}.lean' for n in got}=={n for n in z.namelist() if n.startswith('src/')}
 log=lambda label:z.read(r+label+'.log').decode()
 ax=log('Axioms'); endpoints=log('Endpoint');graph=log('Graph')
 assert 'TRUST\t0\n' in graph and 'COMPLETE\t10723\n' in graph
 assert all(log(x).endswith('exit 0\n') for x in ['Graph','Types','Axioms','Endpoint'])
 seen=set();uses=set()
 for e in m['modules']:
  n=e['module'];row=rows[n]
  b=z.read(row['path'])
  assert len(b)==int(row['source_bytes'])==e['bytes']
  assert sha(b)==row['source_sha256']==e['source_sha256']
  assert blob(b)==row['git_blob']==e['source_git_blob']
  assert row['object_sha256']==e['object_sha256']
  assert set(e['imports'])==set(row['imports'].split(','))
  assert all(rows[x]['object_sha256']==v for x,v in e['imports'].items())
  assert all(x in seen or rows[x]['package']!='delta' for x in e['imports'])
  assert json.loads(z.read(r+n+'.json'))==e
  seen.add(n)
  for k in ['deps','compiler','kernel']:
   t=log(n+'.'+k);assert t.endswith('exit 0\n') and 'error:' not in t and 'warning:' not in t
  assert "'lean', '-t0', '-j1', '-DwarningAsError=true'" in log(n+'.compiler')
  assert f"['leanchecker', '-v', '{n}']\nreplaying {n}\n" in log(n+'.kernel')
  for key in e['definitions']+e['theorems']:
   match=re.search("^'"+re.escape(key)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",ax,re.M)
   assert match,key
   uses.update(filter(None,(match.group(1) or '').split(', ')))
 assert sorted(uses)==m['uses']==['Classical.choice.{u}','Quot.sound.{u}','propext']
 for n in m['endpoints']:
  assert 'theorem '+n+'.{u} :' in endpoints and "'"+n+"' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]" in endpoints
 print(len(got),'new modules,',len(rows),'transitive modules,',len(z.namelist()),'files')
 print('MANIFEST',digests['audit/manifest.json'])
 print('ENTRY',m['endpoints'],rows[m['entry']]['git_blob'])
if __name__=='__main__':
 p=pathlib.Path(sys.argv[1])
 with zipfile.ZipFile(p) as z:check(z)
 print('ARCHIVE',p.name,p.stat().st_size,sha(p.read_bytes()))
