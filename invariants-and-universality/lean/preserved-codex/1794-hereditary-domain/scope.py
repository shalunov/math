from pathlib import Path
import hashlib,re,csv,subprocess
def sha(d):return hashlib.sha256(d).hexdigest()
def table(s):return list(csv.DictReader(Path('manifests',s+'.tsv').read_text().splitlines(),delimiter='\t'))
p={r['module']:r for r in table('public')}
pins={
 'IUOrdinarySets1794':'6a2257b457e7085cc115328f19b5b969d8715f1d',
 'SetValuation1794':'4d4bb7f6c0adbe185967c1b2cde3e5467e2dff52',
 'SetGeneric1794':'6eabae73d62140a5dc028a8faba4b28a66b4456c',
 'SetMinimum1794':'aa1ceb2de38948b4d90d961c55c51cc317666b71',
 'IUFaceDomain1794':'67d7b8bca913efee39e67e379fb0b45e3fe1d34e'}
K='8d61cdbc8a3de4867c00d51b5da6a78f52fb8141'
A='b151343cfe851b1f11638c72a4a9741644487145'
def src(r):
 data=subprocess.check_output(['git','-C','original-workspace/upstream','show',r['commit']+':'+r['path']])
 assert r['sha256']==sha(data) and r['git_blob']==subprocess.check_output(['git','hash-object','--stdin'],input=data).decode().strip()
 return data
for m in list(pins)+['GroundEncoding1794','GroundDecoding1794','PairValuation1794','OrdinaryGraphs1794']:
 r=p[m]
 assert r['commit']==(A if m=='IUFaceDomain1794' else K)
 if m in pins:assert r['git_blob']==pins[m]
 print(m,r['commit'],r['git_blob'],len(src(r)),r['sha256'])
pr=table('print')[0]
s=src(pr).splitlines(keepends=True)
assert b'Missing face tables' in s[5688] and b'\\end{lemma}' in s[5701] and b'\\end{proof}' in s[5718]
print('Manuscript L5689-5702',sha(b''.join(s[5688:5702])))
print('Manuscript L5689-5720',sha(b''.join(s[5688:5720])))
order=Path('order').read_text().splitlines()
srcs=[Path('src',m+'.lean').read_bytes() for m in order]
for m,d in zip(order,srcs):
 assert d.decode().endswith('\n')
 assert b'set_option autoImplicit false' in d and b'set_option warningAsError true' in d
 assert not re.search(rb'\b(?:Hull|Own|club|sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by|extern|opaque|nonrec)\b',d),m
assert b'\xe2\x88\x80 y \xe2\x88\x88 V, y \xe2\x88\x88 s' in srcs[order.index('GroundClosure1794')]
assert len(srcs)==40
print('No fragment or bypass references in new proof source')
print('Replacement restricted to ground outputs')
print('Bytes',sum(map(len,srcs)),'lines',sum(d.count(b'\n') for d in srcs),'sha256',sha(b''.join(srcs)))
