from pathlib import Path
import sys,re
seen=set()
roots=['public','src']
def visit(p):
 if p in seen:return
 seen.add(p)
 for name in re.findall('^(?:public )?import (?:all )?([.a-zA-Z0-9_]+)',p.read_text(),re.M):
  if name.split('.')[0] in ('Lean','Mathlib','Std','Batteries','Qq','Aesop','Init'):continue
  q=name.replace('.','/')+'.lean'
  visit(next(Path(k)/q for k in roots if (Path(k)/q).exists()))
 print(p)
for f in sys.argv[1:]:visit(Path(f))
