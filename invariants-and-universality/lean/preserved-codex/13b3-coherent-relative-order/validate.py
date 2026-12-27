import re,sys,hashlib,subprocess,csv
from pathlib import Path
n=sys.argv[1]
read=lambda p:Path(p).read_text()
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
src=f'src/{n}.lean'
obj=f'out/{n}.olean'
p='evidence/'+n+'.'
s,k,a=[read(p+l+'.log') for l in ['strict','kernel','audit']]
for l in [s,k,a]:
 assert sha(src) in l and sha(obj) in l
 assert l.endswith('exit 0\n') and not re.search(r'^exit (?!0\b)|sorryAx|warning:|error:',l,re.M)
assert re.findall('^replaying (.*)$',k,re.M)==[n]
assert sha(p+'audit.lean') in a and sha(p+'strict.log') in k and sha(p+'kernel.log') in a
ax=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",a,re.M)
assert ax and [x[0] for x in ax]==re.findall(r'^#print axioms (.+)$',read(p+'audit.lean'),re.M)
assert all(set(x.strip() for x in re.sub(r'\.\{[^}]*\}','',items).split(',') if x.strip())<={'propext','Quot.sound','Classical.choice'} for _,items in ax)
Path(p+'axioms.tsv').write_text(''.join(x+'\t'+ ' '.join(v.split())+'\n' for x,v in ax))
print(n,len(ax),'standard-only, strict, native, replay OK',sha(src),sha(obj))
