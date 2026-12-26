"""Verify source and named receipt identities without running Lean."""
import hashlib
from pathlib import Path
import re
import sys
import zipfile
if len(sys.argv)>1:
 z=zipfile.ZipFile(sys.argv[1])
 assert z.testzip() is None
 assert len(z.namelist())==len(set(z.namelist()))
 read=z.read
else:
 read=lambda n: Path(__file__).with_name('README.md').parent.joinpath(n).read_bytes()
def txt(n):return read(n).decode('utf-8')
def sha(x):return hashlib.sha256(x).hexdigest()
def git(x):return hashlib.sha1(f'blob {len(x)}\0'.encode()+x).hexdigest()
checks=txt('SHA256SUMS').splitlines()
for l in checks:
 h,p=l.split('  ',1)
 assert sha(read(p))==h,p
if len(sys.argv)>1:assert set(z.namelist())=={'SHA256SUMS'}|{l.split('  ',1)[1] for l in checks}
rows=[l.split('\t') for l in txt('manifest.tsv').splitlines()[1:]]
order=txt('order.txt').split()+['AltAudit']
assert [a[0] for a in rows if a[1]=='new']==order
assert [sum(a[1]==v for a in rows) for v in ('public','prior','new')]==[65,15,12]
seen=set()
for m,kind,p,n,blob,src,obj,imp in rows:
 assert m not in seen
 assert all(i in seen or i.startswith(('Mathlib','Init','Std','Lean','Aesop','Batteries','Qq')) for i in imp.split()),m
 seen.add(m)
 if kind!='new':continue
 x=read(p)
 assert (len(x),git(x),sha(x))==(int(n),blob,src),p
 assert ' '.join(re.findall(r'^import (\w+)',x.decode(),re.M))==imp
 strict=txt('receipts/'+m+'.strict')
 kernel=txt('receipts/'+m+'.kernel')
 assert blob in strict and 'Lean (version 4.35.0' in strict
 assert f'lean -j2 -t0 -DwarningAsError=true -DautoImplicit=false -o {m}.olean {m}.lean' in strict
 assert 'strict compiler exit 0' in strict and 'error:' not in strict and 'warning:' not in strict
 assert f'leanchecker -v {m}\nreplaying {m}\n' in kernel and kernel.endswith('named kernel exit 0\n')
 for log in (strict,kernel):
  assert f'{src}  {m}.lean\n' in log and f'{obj}  {m}.olean\n' in log
remaining={a[0]:a[-1].split() for a in rows}
def traverse(m):
 if m in remaining:
  for i in remaining.pop(m):traverse(i)
traverse('AltAudit')
assert not remaining
print('Module identities and order verified for 65 public, 15 prior and 12 new modules.')
print('All 12 new sources match both named strict and independent kernel records.')
idx=[l.split('\t') for l in txt('declarations.tsv').splitlines()]
assert len(idx)==len(set(i[3] for i in idx))==139
aud=txt('receipts/AltAudit.strict')
for m,line,kind,n in idx:
 assert txt('src/'+m+'.lean').splitlines()[int(line)-1].startswith(kind+' '+n.removeprefix('IU223.Alt.'))
 assert re.search('^@?'+re.escape(n)+' :',aud,re.M),n
 assert ("'"+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in aud or
         "'"+n+"' does not depend on any axioms" in aud),n
assert aud.count('axioms')==139
print('All 139 explicitly named new declarations have audited types and only standard axiom dependencies.')
print('Checked',len(checks),'member hashes. Existing dependency source and object files are referenced, not bundled.')
