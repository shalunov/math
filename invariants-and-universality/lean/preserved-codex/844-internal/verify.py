import sys,re
from pathlib import Path
audit=Path(sys.argv[1]).read_text()
kernel=Path(sys.argv[2]).read_text()
rows=Path('declarations.tsv').read_text().splitlines()
allowed={'propext','Classical.choice','Quot.sound'}
roots=['IU842.printed_internal_raw_comparisons_8_4_2']
names=roots.copy()
for row in rows:
 mod,kind,name=row.split('\t')
 names.append(name)
 if kind=='theorem':roots.append(name)
for name in names:
 m=re.search("'"+re.escape(name)+"' (?:does not depend on any axioms|depends on axioms: "+r"\[([^\]]*)\])",audit)
 if not m:raise RuntimeError(name)
 if m[1]:
  axioms=set(re.sub(r'\.\{[u0-9_ ,]+\}', '', m[1]).replace('\n',' ').replace(' ','').split(','))
  assert axioms<=allowed,(name,axioms)
  if name=='IU844.printed_internal_positive_part_8_4_4':assert axioms==allowed
assert set(re.findall('^AXIOM (.*)$',kernel,re.M))==allowed
assert set(re.findall('^PASS (.*) equal statement, proof and universe parameters$',kernel,re.M))==set(roots)
print('Transitive #print axioms audit passed for',len(names),'roots')
print('Fresh replay verified exact statements, proof terms and universe parameters at',len(roots),'named theorem roots')
