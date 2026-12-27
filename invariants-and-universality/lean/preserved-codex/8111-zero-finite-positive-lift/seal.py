from bind import P,sha,git,read,table,tsv,srcim
import re,zipfile,sys
data={}
def add(k):
 assert k not in data
 data[k]=read(k)
 return data[k]
rows=table('source-order.tsv')
assert len(rows)==346 and rows[:333]==table('inputs/imports.tsv')
deps={}
for r in rows:
 m=r['module']
 im=set(r['imports'].split(','))-{'','Lean','Init'}
 assert m not in deps and im<=set(deps),m
 deps[m]=im.union(*(deps[k] for k in im))
assert deps['P8111Audit']|{'P8111Audit'}==set(deps)
assert deps['RelativeZFC824'] & deps['D8111Boards']=={'CohenModel'}
assert len(deps['K8111Boards'])==255
assert all(b'error' not in read('logs/'+k+'.log') for k in ['P8111Audit'])
receipts=table('receipts.tsv')
assert P('order.txt').read_text().split()==[r['module'] for r in receipts]
for r,s in zip(receipts,rows[333:],strict=True):
 assert all(r[k]==s[k] for k in s)
 m=r['module']
 b=add(r['path'])
 o=add('build/'+m+'.olean')
 l=add('logs/'+m+'.log')
 a=add('logs/'+m+'.kernel.log')
 assert sha(b)==r['source_sha256'] and git(b)==r['git_blob']
 assert srcim(b)==r['imports'].split(',')
 assert not re.search(rb'\b(sorry|admit|sorryAx|axiom|unsafe|native_decide|implemented_by)\b',re.sub(rb'/-.*?-/',b'',b,flags=re.S))
 assert r['strict_rc']==r['kernel_rc']=='0'
 assert len(o)==int(r['olean_bytes']) and sha(o)==r['olean_sha256']
 assert sha(l)==r['strict_log_sha256'] and sha(a)==r['kernel_log_sha256']
 assert (m=='P8111Audit' or not l) and a.strip()==('replaying '+m).encode()
 assert not re.search(rb'warning:|error:|sorryAx',l)
decl={r['declaration']:r for r in table('declarations.tsv')}
aud=[]
lines=data['logs/P8111Audit.log'].decode().splitlines()
for n,line in enumerate(lines,1):
 if not line.startswith("'IU8111DC."):continue
 end=n
 while line.rstrip().endswith(','):
  line+=' '+lines[end].strip()
  end+=1
 m=re.fullmatch(r"'(IU8111DC\.[^']+)' (?:depends on axioms: \[(.+)\]|does not depend on any axioms)",line)
 assert m,line
 d=decl.pop(m[1])
 t=m[2] or ''
 assert set(t.split(', '))<={'','propext','Classical.choice','Quot.sound'}
 aud.append(dict(d,transitive_axioms=t,raw_line=n,raw_end=end))
assert len(aud)==150 and not decl
tsv('axioms.tsv',aud)
for f in P('inputs').iterdir():
 assert f.is_file()
 add(str(f))
for k in ['check','verify','env','audit.py','bind.py','seal.py','collect.py','order.txt','declarations.tsv','axioms.tsv','source-order.tsv','receipts.tsv']:add(k)
print(len(rows),'project modules,',len(aud),'audit reports,',sum(r['kind']=='theorem' for r in aud),'theorems')
print('common providers',deps['RelativeZFC824'] & deps['D8111Boards'])
if '--seal' not in sys.argv:sys.exit(0)
add('README.md')
data['SHA256SUMS']=''.join(sha(b)+'  '+k+'\n' for k,b in sorted(data.items())).encode()
p=P('IU-8.11.1-zero-finite-positive-lift-279e5fc4.zip')
with zipfile.ZipFile(p,'x') as z:
 for name,b in sorted(data.items()):
  info=zipfile.ZipInfo(name)
  info.external_attr=(0o100755 if name in ['check','verify'] else 0o100644)<<16
  z.writestr(info,b,zipfile.ZIP_DEFLATED,compresslevel=9)
with zipfile.ZipFile(p) as z:
 assert z.testzip() is None and z.namelist()==sorted(data)
 assert all(z.read(k)==b for k,b in data.items())
 for line in z.read('SHA256SUMS').decode().splitlines():
  h,k=line.split('  ',1)
  assert sha(z.read(k))==h
print(p.resolve(),p.stat().st_size,sha(read(p)),len(data))
