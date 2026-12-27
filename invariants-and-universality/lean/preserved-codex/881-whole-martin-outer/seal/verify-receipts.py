"""Check the complete delta and the named kernel and stock axiom logs."""
import pathlib,re,csv,hashlib
P=pathlib.Path
def sha(b):return hashlib.sha256(b).hexdigest()
def rows(f):return list(csv.DictReader(open(f),delimiter='\t'))
s=P('run/receipts/IU881MartinOuterAudit.strict').read_text()
names=P('Heads.txt').read_text().splitlines()
seen={r['module'] for r in rows('Providers.tsv')}
actual=[]
order=rows('run/source-order.tsv')
assert [r['module'] for r in order]==P("Modules.txt").read_text().splitlines()
assert set(P('src').glob('*.lean'))=={P(r['path']) for r in order}
for r in order:
 m=r['module']
 assert m not in seen and set(r['imports'].split(','))<=seen
 seen.add(m)
 f=P(r['path'])
 assert sha(f.read_bytes())==r['source_sha256']
 strict=P('run/receipts/'+m+'.strict').read_text()
 ker=P('run/receipts/'+m+'.kernel').read_text()
 assert ('compiler exit 0' in strict and 'kernel exit 0' in ker and r['git_blob'] in strict)
 assert re.findall(r'^replaying (.*)$',ker,re.M)==[m],m
 assert all(r[key] in log for log in [strict,ker] for key in ['source_sha256','olean_sha256'])
 if P('run/objects/'+m+'.olean').is_file():
  assert sha(P('run/objects/'+m+'.olean').read_bytes())==r['olean_sha256']
 actual.extend((n if n.startswith(('IU881.','printed_martin_')) else 'IU881.Freeze.Block.Fourier.'+n) for n in re.findall(r'^(?:theorem|def|abbrev|structure|instance) ([^\s]+)',f.read_text(),re.M))
assert names==actual and len(set(names))==len(names)
axioms=[]
for n in names:
 e=re.search("'"+re.escape(n)+"' (?:does not depend on any axioms|depends on axioms: \\[([^\\]]*)\\])",s)
 assert e,n
 if e[1]:assert set(e[1].split(', ')) <= {'propext','Classical.choice','Quot.sound'}, (n,e[1])
 axioms.append(e[0])
 assert re.search(r"^"+re.escape(n)+r"(?:\.\{[^}]+\})?\s",s,re.M),n
out=P('run/receipts/named-axioms.txt')
report='\n'.join(axioms)+'\n'
if out.exists():assert out.read_text()==report
else:out.write_text(report)
print(len(order),'strict and separate named kernel passes')
print(len(names),'new public heads, standard axioms only')
print(sum(n.startswith('theorem ') for r in order for n in P(r['path']).read_text().splitlines()),'new theorems')
