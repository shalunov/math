from pathlib import Path as P
import csv,hashlib,re,collections
def tsv(f,rows):P(f).write_text(''.join('\t'.join(map(str,r))+'\n' for r in rows))
def rows(f):return list(csv.DictReader(open(f),delimiter='\t'))
def modules(f):return {r['module']:r for r in rows(f)}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def blob(p):
 data=p.read_bytes()
 return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
group=modules('manifest/combined-order.tsv')
new=modules('manifest/new-source.tsv')
old=modules('manifest/providers.tsv')
up=modules('upstream/closure.tsv')
gch=modules('gch/closure.tsv')
standard=modules('manifest/standard.tsv')
deps={m:list(filter(bool,r['imports'].split(','))) for m,r in group.items()}
prove={m for m in new if new[m]['kind']=='proof'}
aud=set(new)-prove
for m,d in new.items():
 imp=['Init',*d['direct_imports'].split(',')]
 if m in deps:assert deps[m]==imp,(m,deps[m],imp)
 deps[m]=imp
assert set(old)|set(up)|set(gch)|set(standard)|set(new)==set(deps)
def visit(roots):
 out=[]
 done=set()
 def dfs(m):
  if m in done:return
  done.add(m)
  for d in deps[m]:dfs(d)
  out.append(m)
 for root in roots:dfs(root)
 return out
ordered=visit(list(new))
g=set(visit(['PositiveGroups1796']))
l=set(visit(['RealPositiveHost1796']))
positive=set(visit(['ConsistentPositive1796']))
both=set(visit(['JointBounds1796']))
assert both&set(new)==prove
assert set(ordered)==set(deps)
assert set(m for m in old if old[m]['revision']=='Positive1796')<=g
tab=[['module','groups','real','consistent_positive','joint','provider','source_sha256','object_sha256','imports']]
for m in ordered:
 if m in new:code='new-source';a=new[m];s=a['source_sha256'];b=a['object_sha256']
 elif m in old:code='providers';a=old[m];s=a['sha256'];b=a['olean_sha256']
 elif m in up:code='upstream/closure';a=up[m];s=a['sha256'];b=a['object_sha256']
 elif m in gch:code='gch/closure';a=gch[m];s=a['sha256'];b=a['object_sha256']
 else:code='standard';a=standard[m];s=a['source_sha256'];b=a['object_sha256']
 tab.append([m,int(m in g),int(m in l),int(m in positive),int(m in both),code,s,b,','.join(deps[m])])
tsv('manifest/import-order.tsv',tab)
checks=modules('receipts/checks.tsv')
byName={r['theorem']:r for r in rows('receipts/axioms.tsv')}
allthms={}; audited=collections.Counter();cs=0
details=[['audit','declarations','modules','source_sha256','strict_log_sha256','kernel_log_sha256','audited_modules']]
for m in new:
 a=new[m]
 c=checks[m]
 assert c['strict_exit']==c['kernel_exit']=='0'
 code=P(a['path']).read_text()
 log=P(c['strict_log']).read_text()
 assert log.startswith('+ lean --trust=0 -j2 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false ')
 assert not re.search(r'^(.*: )?(error|warning):',log,re.M)
 assert 'leanchecker -v '+m+'\n' in P(c['kernel_log']).read_text()
 if m in prove:
  for name in re.findall(r'^theorem ([a-zA-Z0-9_.]+)',code,re.M):
   k='IU1796.History.'+name
   assert k not in allthms
   allthms[k]=m
 else:
  assert 'Trust level 0' in log
  cc,mc=map(int,re.search('Axiom audit passed on (\\d+) new declarations across (\\d+) modules',log).groups())
  d=re.findall('^Checked (\\w+) ',log,re.M)
  assert len(d)==cc and len(set(d))==mc
  audited.update(set(d));cs+=cc
  details.append([m,cc,mc,a['source_sha256'],c['strict_sha256'],c['kernel_sha256'],','.join(sorted(set(d)))])
assert allthms.keys()==byName.keys() and audited==collections.Counter(prove)
tsv('receipts/audits.tsv',details)
summary=[['theorem','module','source_git','source_sha256','object_sha256','strict_log','strict_sha256','kernel_log','kernel_sha256','kernel_git','axiom_log','axiom_log_sha256','result']]
for n,m in allthms.items():
 a=new[m];c=checks[m];r=byName[n];u=checks[r['audit']]
 assert "'"+n+"' "+r['result'] in P(u['strict_log']).read_text()
 summary.append([n,m,a['git_blob'],a['source_sha256'],a['object_sha256'],c['strict_log'],c['strict_sha256'],c['kernel_log'],c['kernel_sha256'],blob(P(c['kernel_log'])),u['strict_log'],u['strict_sha256'],r['result']])
tsv('receipts/named.tsv',summary)
pre=P('@ORIGINAL_WORKSPACE_ROOT@/Positive1796')
historical=P('@ORIGINAL_WORKSPACE_ROOT@/FixedCardinal')
refs=[['module','local_path','source_git','source_sha256','object_sha256','original_kernel_log','original_log_git','original_log_sha256','role']]
for root,items in [(pre,['PositiveProducer1796','ProductTopology1796','PositiveProducts1796']),(historical,['Hilbert','Assembly','ApplyOmission'])]:
 for m in items:
  p=root/('src' if root==pre else '')/(m+'.lean')
  obj=root/('objects' if root==pre else '')/(m+'.olean')
  log=(root/'logs'/(m+'.kernel') if root==pre else root/'receipts/logs'/(m+'.log'))
  row=modules(root/'receipts/checks.tsv')[m]
  assert sha(p)==row['source_sha256'] and sha(obj)==row['object_sha256']
  assert log.read_text().endswith('replaying '+m+'\nexit 0\n')
  refs.append([m,p,blob(p),sha(p),sha(obj),log,blob(log),sha(log),'retained import' if root==pre else 'ordinary reference only'])
tsv('manifest/retained.tsv',refs)
print('groups',len(g),'lengths',len(l),'combined positive',len(positive),'joint',len(both),'total',len(ordered))
print(len(prove),'proof modules',len(aud),'audits',len(byName),'theorems',cs,'audited declarations')
print('source bytes',sum(int(a['bytes']) for a in new.values()),'lines',sum(int(a['lines']) for a in new.values()))
