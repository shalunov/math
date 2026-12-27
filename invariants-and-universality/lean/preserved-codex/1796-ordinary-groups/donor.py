from warm import *
pin='fd8721389c0108b1013e503a506e76d0ca408ef9'
root=P('donor')
d=root/'invariants-and-universality/lean/preserved-codex'
o=d/'1794-ordinary-sets'; i=d/'1794-internal-arrays'
proofs=tab(o/'SOURCE-DELIVERY.tsv')
delta=tab(i/'manifests/delta.tsv')
delta.update(tab(i/'manifests/full-names-source-bindings.tsv'))
binding=tab(o/'manifests/bindings.tsv')
assert len(warm.keys()&proofs.keys())==57
used=set()
def visit(m):
 if m in used or m in ext:return
 if m in warm:
  assert m in proofs
  return
 used.add(m)
 f=root/proofs[m]['published_source']
 for n in re.findall(r'(?m)^(?:public )?import\s+([\w.]+)',f.read_text()):visit(n)
visit('SetPresentation1794')
print('inputs needed',len(used))
req=open('imports.list','w')
for m,r in proofs.items():
 path=r['published_source']
 assert cmd('git','-C',root,'rev-parse',pin+':'+path)==r['git_blob'],m
 if m in warm:
  assert r['source_sha256']==warm[m]['source_sha256'] and r['git_blob']==warm[m]['git_blob'],m
 else:
  p=root/path
  assert sh(p)==r['source_sha256'] and cmd('git','hash-object',p)==r['git_blob'],m
  t=delta[m] if m in delta else binding[m]
  assert t.get('sha256',t.get('source_sha256'))==sh(p) and t['git_blob']==r['git_blob']
  if m in used:
   print(m,p.parent,file=req)
print(len(used & delta.keys()),len(used & binding.keys()),len(proofs))
