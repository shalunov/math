from pathlib import Path
import re
roots=[s.split()[2] for s in Path('Audit.lean').read_text().splitlines() if s.startswith('#print axioms ')]
fresh=Path('logs/fresh.log').read_text().splitlines()
assert [l[5:] for l in fresh if l.startswith('PASS ')][:-1]==roots
assert fresh[-1]=='PASS fresh kernel replay of all '+str(len(roots))+' named closures over original verified providers'
terms=Path('terminals').read_text().splitlines()
assert terms==[s.split()[1] for s in Path('Audit.lean').read_text().splitlines() if s.startswith('import ')]
modules=Path('modules').read_text().splitlines()
assert len(modules)==len(set(modules))
ds=[]
for m in modules:
 stack=[]
 for l in Path('src',m+'.lean').read_text().splitlines():
  if l.startswith('namespace '):stack.append(l.split()[1])
  if l.startswith('end '):assert stack.pop()==l.split()[1]
  hit=re.match(r'^(?:noncomputable )?(theorem|def|abbrev|structure|inductive) ([^ (]+)',l)
  if hit:ds.append((hit[1],'.'.join(stack+[hit[2]])))
 assert not stack
assert len(ds)==len(set(roots))==len(roots)
assert {n for _,n in ds}==set(roots)
print('PASS',len(roots),'explicit declarations,',sum(k=='theorem' for k,n in ds),'theorems, all named roots match fresh replay')
