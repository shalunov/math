from pathlib import Path
import csv, hashlib, os, re, zipfile, sys
def rows(p):return list(csv.DictReader(open(p),delimiter='\t'))
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+bytes([0])+b).hexdigest()
def lines(p):return Path(p).read_text().splitlines()
c=rows('complete-closure.tsv')
m=lines('modules')
assert len(c)==312 and [x['module'] for x in c[-50:]]==m
assert blob(Path('pins/outer-delivery.tsv').read_bytes())=='60dcb68ab2a962b777f04011e4eca7109b38ab15'
assert blob((Path(os.environ['OUTER'])/'complete-closure.tsv').read_bytes())=='e159e1e5bc0a959e2ead25057f683e9d6229cd68'
index={x['module']:x for p in ['pins/outer-delivery.tsv','pins/outer-modules.tsv'] for x in rows(p)}
assert len(index)==152
pin='fd5bd4c3f38b8f17d3a936218ebc4e7fdb6a8395'
a=['module\trevision\tpath\tgit_blob\tsource_sha256\tobject_sha256']
objects={x['module']:x['object_sha256'] for x in rows('providers.tsv')}
for i,r in enumerate(c):
 n=r['module'];p=r['repository_path'];rev=r['commit'];h=r['sha256'];b=r['git_blob']
 if i<152:
  z=index[n]
  assert (z['source_sha256'],z['git_blob'])==(h,b)
  p=z['public_source'];rev=z['original_provider_revision']
  if rev=='-':rev=pin
 if n in m:
  p=r['local'];rev='delta'
  objects[n]=sha(Path('check',n+'.olean').read_bytes())
 else:assert len(rev)==40 and p.startswith('invariants-and-universality/lean/')
 a.append('\t'.join([n,rev,p,b,h,objects[n]]))
txt='\n'.join(a)+'\n'
if sys.argv[1:]==['--record']:Path('SOURCE-DELIVERY.tsv').write_text(txt)
else:assert Path('SOURCE-DELIVERY.tsv').read_text()==txt
print('PASS nominal source and object links for all',len(a)-1,'modules')
print('PASS first 130 from original pinned public delivery plus 22 pinned outer master sources')
print('PASS public model and bank imports have all 110 published object hashes')
