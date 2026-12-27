from pathlib import Path
import csv,re,hashlib,json
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def read(p):return Path(p).read_bytes()
def digest(p):return sha(read(p))
old=list(csv.DictReader(Path('../history/evidence/ordered.tsv').open(),delimiter='\t'))
frozen=json.loads(read('evidence/providers.json'))
assert len(frozen)==len(old)==8
assert digest('../history/SHA256SUMS')=='0eca7f09b3525d56871326addaf654748c0c4d5ab867cec42cbf67b7b8814d83'
assert digest('../history/evidence/ordered.tsv')=='0d357bb5d62874bd0ab2505f5440119635be8bad71a97047dce1e9936edb6c12'
for n,(r,v) in enumerate(zip(old,frozen)):
 assert r['module']==v['module']
 if n==7:
  r['source']='../history/'+r['source']
  r['object']='../history/'+r['object']
  r['origin']='retained@authorized-original-record'
 elif n==6:
  r['origin']='shalunov/math@'+v['public_commit']+':'+v['public_path']
 elif n==4:
  r['origin']+='; immutable blob https://api.github.com/repos/shalunov/math/git/blobs/'+r['git']
 src=read(r['source'])
 assert len(src)==v['source_bytes']==int(r['bytes'])
 assert sha(src)==v['source_sha256']==r['sha256']
 assert blob(src)==v['source_git_blob']==r['git']
 assert digest(r['object'])==v['olean_sha256']==r['object_sha256']
 assert re.findall(r'^import ([\w.]+)',src.decode(),re.M)==v['imports']
new=["IUActualRelativeLevelGraph","IUActualRelativeSyntaxNumbers","IUActualRelativeLeastDescriptions","IUActualRelativeOrderCuts","IUActualRelativeCoherentOrder"]
rows=old.copy()
receipts=[]
names=set()
std=set()
for n in new:
 prior=rows[-1]
 src='src/'+n+'.lean'
 obj='out/'+n+'.olean'
 b=read(src)
 assert b.endswith(b'\n') and b'\r' not in b
 assert re.findall(r'^import ([\w.]+)',b.decode(),re.M)==[prior['module']]
 assert not re.search(r'\b(?:unsafe|sorry|admit|axiom|opaque|set_option|implemented_by)\b',re.sub(r'/-.*?-/','',b.decode(),flags=re.S))
 rows.append(dict(zip(old[0].keys(),[n,len(b),sha(b),blob(b),digest(obj),src,obj,'new-local',prior['module']])))
 base='evidence/'+n+'.'
 s,k,a=[read(base+l+'.log').decode() for l in ('strict','kernel','audit')]
 for log in [s,k,a]:
  assert all(h in log for h in [sha(b),digest(obj),prior['sha256'],prior['object_sha256'],digest('evidence/providers.json'),digest('../history/SHA256SUMS')])
  assert log.endswith('exit 0\n') and not re.search('^exit (?!0\\b)|warning:|error:|sorryAx',log,re.M)
 assert 'lean -t0 -DautoImplicit=false -DrelaxedAutoImplicit=false -Ddebug.skipKernelTC=false -DwarningAsError=true' in s
 assert 'leanc -c' in s and ('leanchecker --verbose '+n+'\n') in k
 assert 'Lean (version 4.35.0' in s and '56a005855ea17e0b0958f73ec801ae140b0a1679' in s
 assert re.findall('^replaying (.*)$',k,re.M)==[n]
 assert str(Path(prior['object']).resolve())+'\n' in s
 assert blob(b) in s and digest('out/'+n+'.o') in s
 assert digest(base+'strict.log') in k and digest(base+'kernel.log') in a and digest(base+'audit.lean') in a
 ax=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",a,re.M)
 assert len(ax)==len(re.findall(r'^(?:theorem|lemma|structure|def|abbrev) ',b.decode(),re.M))
 assert len(ax)==len(read(base+'axioms.tsv').splitlines())
 for name,axs in ax:
  assert name not in names
  names.add(name)
  std.update(q.strip() for q in re.sub(r'\.\{[^}]*\}','',axs).split(',') if q.strip())
 receipts.append([n,len(b.splitlines()),len(ax),0,0,0,0]+[digest(base+t) for t in ['strict.log','kernel.log','audit.log','audit.lean','axioms.tsv']]+[digest('out/'+n+'.o')])
assert std=={'propext','Quot.sound','Classical.choice'} and len(names)==133
def write(name,cols,rows):
 with open('evidence/'+name+'.tsv','w',encoding='utf-8') as f:
  w=csv.writer(f,delimiter='\t',lineterminator='\n')
  w.writerow(cols);w.writerows(rows)
write('ordered',list(old[0].keys()),[list(r.values()) for r in rows])
write('receipts',['module','lines','names','lean_exit','native_exit','named_kernel_exit','axiom_exit','strict_sha256','kernel_sha256','audit_sha256','audit_input_sha256','axioms_tsv_sha256','native_object_sha256'],receipts)
print('Inputs',len(old),'new',len(new),'named',len(names),'axioms',sorted(std))
for r in rows[8:]:print(r['module'],r['bytes'],r['git'],r['sha256'],r['object_sha256'])

