from pathlib import Path as P
import re,hashlib,csv
mods=P('pins/new.txt').read_text().splitlines()
h=lambda s:hashlib.sha256(s).hexdigest()
p=P('pins/source-order.tsv').read_bytes()
blob=lambda s:hashlib.sha1(b'blob '+str(len(s)).encode()+b'\0'+s).hexdigest()
assert blob(p)=='b604c03073d44a042078d689b498198a8c37da40'
rows={x['module']:x for x in csv.DictReader(p.decode().splitlines(),delimiter='\t')}
seen={'Init','Lean'}
with open('pins/dependency-objects.tsv','w') as o:
 print('module\tobject_sha256',file=o)
 for x in csv.DictReader(open('pins/imports.tsv'),delimiter='\t'):
  m=x['module'];b=P('src',m+'.lean').read_bytes()
  assert x['gitBlob']==rows[m]['gitBlob']==blob(b)
  assert x['sha256']==rows[m]['sha256']==h(b)
  assert set(x['imports'].split(','))<=seen
  seen.add(m)
  print(m,h(P('obj',m+'.olean').read_bytes()),sep='\t',file=o)
assert len(seen)==146
with open('pins/named.txt','w') as names, open('pins/new.tsv','w') as new:
 print('module\tsource\tbytes\tgitBlob\tsha256\timports',file=new)
 for m in mods:
  f=m+'.lean';s=P(f).read_bytes()
  ds=re.findall(r'^import (\w+)',s.decode(),re.M)
  assert ds and set(ds)<=seen and m not in seen
  seen.add(m)
  print(m,f,len(s),blob(s),h(s),','.join(ds),sep='\t',file=new)
  for n in re.findall(r'^theorem ([\w.]+)',s.decode(),re.M):print('IU332AD.'+n,file=names)
P('checks/Axioms.lean').write_text('import IU332Whole\n'+''.join('#print axioms '+n+'\n' for n in P('pins/named.txt').read_text().splitlines()))
print('Imported 144 public modules, 15 new. Named targets:',len(P('pins/named.txt').read_text().splitlines()))
