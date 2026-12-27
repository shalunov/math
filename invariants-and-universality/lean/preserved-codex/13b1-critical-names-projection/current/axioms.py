from pathlib import Path
import re,sys
roots=[s.split()[2] for s in Path('Audit.lean').read_text().splitlines() if s.startswith('#print axioms ')]
out=Path(sys.argv[1]).read_text()
reports=re.findall(r"'([^']+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])",out)
assert len(roots)==len(set(roots))
assert set(roots)=={r[0] for r in reports} and len(reports)==len(roots)
allowed={'propext','Classical.choice','Quot.sound'}
used=set()
for n,_,line in reports:
 a={v.strip() for v in line.split(',') if v.strip()}
 assert a<=allowed,(n,a)
 used|=a
print('PASS',len(roots),'declarations. Axioms found:',sorted(used))
