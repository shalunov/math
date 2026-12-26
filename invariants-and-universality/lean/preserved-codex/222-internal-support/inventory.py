import pathlib as pl,hashlib as hh,re
P=pl.Path
sha=lambda b:hh.sha256(b).hexdigest()
blob=lambda b:hh.sha1(b'blob %d\0'%len(b)+b).hexdigest()
mods=[s.split('\t')[0] for s in P('order.tsv').read_text().splitlines()[1:]]
new=P('new-order.txt').read_text().splitlines()
strict=P('reports/strict.txt').read_text().splitlines()
kernel=P('reports/kernel.txt').read_text().splitlines()
ax=P('reports/axioms.txt').read_text().splitlines()
assert sorted([l.split()[1] for l in ax if l.startswith("MODULE ")])==sorted(mods+new)
assert [l.split()[1] for l in kernel if l.startswith("replaying ")]==new
lines=['module\tpath\tbytes\tsource_sha256\tgit_blob\tobject_sha256\tdirect_imports']
names=['module\tline\tkind\tname']
for idx,m in enumerate(mods+new):
 src=P('public' if m in mods else '.')/(m+'.lean')
 obj=P('public' if m in mods else 'final')/(m+'.olean')
 data=src.read_bytes()
 impor=re.findall('^import ([^ \\n]+)',data.decode(),re.M)
 h=sha(data)
 o=sha(obj.read_bytes())
 for i in impor:
  assert i=='Lean' or i in (mods+new)[:idx],(m,i)
 lines.append('\t'.join((m,str(src),str(len(data)),h,blob(data),o,','.join(impor))))
 if m in new:
  assert data.endswith(b'\n')
  assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|opaque)\b',data.decode())
  assert 'PASS '+m+' '+h+' '+o in strict and 'PASS '+m+' '+h+' '+o in kernel
  for i,l in enumerate(data.decode().splitlines(),1):
   x=re.match('^(theorem|def|structure) ([^ ({]+)',l)
   if x:
    name='IU222FO.'+x[2]
    assert 'OWN '+name+' '+m in ax
    names.append('\t'.join((m,str(i),x[1],name)))
    if x[1]=='theorem':assert any(t.startswith("'"+name+"' ") for t in ax),name
assert len(names)==293
P('reports/modules.tsv').write_text('\n'.join(lines)+'\n')
P('reports/names.tsv').write_text('\n'.join(names)+'\n')
print('verified',len(mods),len(new),len(names)-1)
