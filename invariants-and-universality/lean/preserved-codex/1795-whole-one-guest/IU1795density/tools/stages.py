"""Cross-check original stage evidence without invoking the compiler or the kernel."""
import csv, hashlib, re
from pathlib import Path
from collections import Counter
from itertools import chain
P=Path
def sha(b):return hashlib.sha256(b).hexdigest()
def read(f):return list(csv.DictReader(P(f).open(),delimiter='\t'))
def write(f,rows):P(f).write_text(''.join('\t'.join(map(str,row))+'\n' for row in rows))
stages=['IU1795'+s for s in 'metric cauchy size parts scalar linear sum norm banach density'.split()]
rows=[('order','stage','source','module','kind','source_bytes','source_sha256','observed_olean_sha256','strict_receipt_sha256','kernel_receipt_sha256','imports','axioms_sha256')]
project=read('manifests/ordered.tsv')
oldmods={r['module'] for r in project if r['role']=='public'}
assert len(oldmods)==230
assert len(project)==354
allnew=[r['module'] for r in project if r['role'] in ('new','retained')]
assert len(allnew)==123
src=[]
bodies=[]
names={}
kinds=Counter()
deps=Counter()
for stage in stages:
 root=P('..')/stage
 ordered=(root/'order').read_text().splitlines()
 local={r['module']:r for r in read(root/'manifests/ordered.tsv')}
 closure={r['module']:r for r in read(root/'manifests/closure.tsv')}
 compiled=read(root/'receipts/compiled.tsv')
 assert ordered==[r['module'] for r in compiled[:-1]]
 assert len(ordered)==len(set(ordered))
 audit=compiled[-1]['module']
 assert 'Audit' in audit
 delta=read(root/'manifests/delta.tsv')
 ax=read(root/'receipts/axioms.tsv')
 assert [v['name'] for v in delta]==[v['name'] for v in ax]
 kinds.update(v['kind'] for v in delta)
 for item in ax:
  d=item['dependencies']
  assert set(d.split(','))<={'none','propext','Classical.choice','Quot.sound'}
  assert item['name'] not in names
  names[item['name']]=stage
  deps[d]+=1
 b=[]
 for record in compiled:
  m=record['module']
  info=local[m]
  assert record['kernel_exit']==record['strict_exit']=='0'
  assert record['olean_sha256']==closure[m]['observed_olean_sha256']
  assert record['source_sha256']==closure[m]['source_sha256']==info['sha256']
  rel=info['source']
  data=(root/rel).read_bytes()
  assert record['source_sha256']==sha(data)
  assert (root/'build'/(m+'.lean')).read_bytes()==data
  assert sha((root/'build'/(m+'.olean')).read_bytes())==record['olean_sha256']
  assert not re.search(rb'\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe|extern|implemented_by)\b',data)
  for key in ('kernel','strict'):
   log=(root/'receipts'/(m+'.'+key+'.log')).read_bytes()
   assert record[key+'_log_sha256']==sha(log)
   assert log.endswith(b'exit 0\n') and b'warning:' not in log and b'error:' not in log
  assert m not in oldmods
  assert all(dep in oldmods or dep.startswith('Mathlib.') for dep in info['imports'].split(','))
  if m!=audit:
   oldmods.add(m)
   src.append(m)
   bodies.append(data)
   b.append(data)
   file=root/'receipts'/(m+'.axioms.tsv')
   assert read(file)==[v for v,item in zip(ax,delta) if item['source']==rel]
  else:file=root/'receipts/axioms.tsv'
  rows.append((len(rows),stage,rel,m,'audit' if m==audit else 'proof',len(data),sha(data),record['olean_sha256'],record['strict_log_sha256'],record['kernel_log_sha256'],info['imports'],sha(file.read_bytes())))
 assert sha(b''.join(b))==next(r['sha256'] for r in read(root/'manifests/sources.tsv') if r['scope']=='new proofs')
 print(stage,len(ordered),len(b''.join(b)),len(delta),len(closure))
assert src==allnew
assert len(rows)==134
write('manifests/stages.tsv',rows)
print('proofs',len(src),'audits',len(stages),'bytes',len(b''.join(bodies)),'sha256',sha(b''.join(bodies)))
print(len(names),kinds,deps)
