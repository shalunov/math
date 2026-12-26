"""Verify the bundled source, order, named evidence and declaration reports."""
import hashlib,pathlib,re
root=pathlib.Path(__file__).resolve().parent
def read(f):return (root/f).read_text(encoding='utf-8')
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\x00'+b).hexdigest()
def imports(text):return re.findall(r'^(?:(?:public|private|meta) )*import[ \t]+(?:all[ \t]+)?([A-Za-z0-9_.]+)',text,re.M)
mods=read('order.txt').split()+['NerveAudit']
names={line.split('\t')[0] for line in read('providers.tsv').splitlines()}
assert len(names)==55
assert set(d.name for d in (root/'src').glob('*.lean'))=={m+'.lean' for m in mods}
delta=read('delta.tsv').splitlines()[1:]
assert len(delta)==len(mods)
decls=[]
for n,row in zip(mods,delta):
 m,length,b,s,o,deps=row.split('\t')
 assert m==n
 content=(root/'src'/(n+'.lean')).read_bytes()
 assert int(length)==len(content) and sha(content)==s and blob(content)==b
 imps=imports(content.decode())
 assert deps.split()==imps and set(imps)<=names
 assert n not in names
 names.add(n)
 strict=read('receipts/named/'+n+'.strict')
 kernel=read('receipts/named/'+n+'.kernel')
 for t in [strict,kernel]:
  assert s+'  '+m+'.lean' in t and o+'  '+m+'.olean' in t
 assert 'strict compiler exit 0' in strict and '-j2 -t0 -DwarningAsError=true -DautoImplicit=false' in strict
 assert b in strict and 'version 4.35.0,' in strict and 'error:' not in strict and 'warning:' not in strict
 assert 'named kernel exit 0' in kernel and ('replaying '+n+'\n') in kernel
 if n!='NerveAudit':
  decls.extend(n+'\tIU223.'+d for d in re.findall(r'^(?:structure|theorem|abbrev|def) ([\w.]+)',content.decode(),re.M))
assert decls==read('declarations.tsv').splitlines()
reports=read('receipts/named/NerveAudit.strict')
for d in decls:
 n=d.split('\t')[1]
 match=re.search("'"+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",reports)
 assert match,n
 assert set((match[1] or '').replace('\n','').replace(' ','').split(','))<={'','propext','Classical.choice','Quot.sound'},n
print(len(mods),'new modules including audit, strict and named kernel receipts matched')
print(len(decls),'declarations checked, allowed axioms only')
print('Conditional internal result. Printed credit remains open.')
