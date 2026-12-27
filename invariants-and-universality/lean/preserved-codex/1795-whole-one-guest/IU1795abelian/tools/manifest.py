from pathlib import Path as P
import csv,hashlib,re,subprocess
from collections import Counter
def sha(p):
 return hashlib.sha256(P(p).read_bytes()).hexdigest()
def blob(p):
 data=P(p).read_bytes()
 return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
def table(p):
 return list(csv.DictReader(P(p).open(),delimiter='\t'))
def write(p,t):
 P(p).write_text(''.join('\t'.join(map(str,row))+'\n' for row in t))
def rows(p,t):
 write(p,[t[0].keys()]+[r.values() for r in t])
old=P('../IU1795truth')
check=old/'SHA256SUMS'
assert sha(check)=='64d1a667e196e382a4bf9896d247036a0cb47ead8bd739c589f33fb46ad9ae4f'
assert sha(old/'manifests/ordered.tsv')=='89d7cea2f58b7eb54bb786ab48286bdb52fb048f4fedbad1eda4f0ea3e137b30'
assert sha(old/'manifests/closure.tsv')=='0478116ec2b4aa29fb3ac192b64c20a59afa29125d88cbb38298771028b89750'
known={l[66:]:l[:64] for l in check.read_text().splitlines()}
for p in ['manifests/ordered.tsv','manifests/closure.tsv','receipts/compiled.tsv','receipts/versions.log','receipts/ForcedOneGuest1795.strict.log','receipts/ForcedOneGuest1795.kernel.log']:
 assert sha(old/p)==known[p]
order=table(old/'manifests/ordered.tsv')
closure=table(old/'manifests/closure.tsv')
assert order.pop()['module']==closure.pop()['module']=='ForcedGuestAudit1795'
assert order[-1]['module']==closure[-1]['module']=='ForcedOneGuest1795'
assert len(order)==385 and len(closure)==4233
assert blob('../print.tex')=='3405598aa5649ec089a6998847d2ebdaf4b58f4c'
assert subprocess.check_output(['git','-C','../mathlib','rev-parse','HEAD'],text=True).strip()=='56a005855ea17e0b0958f73ec801ae140b0a1679'
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in P('receipts/preflight.log').read_text()
write('manifests/print.tsv',[['commit','path','blob','sha256','lines'],['6fcbf322f7427c66d562949b1380a8b2cf5c36c9','invariants-and-universality/Source/Boundary-of-Universality.tex',blob('../print.tex'),sha('../print.tex'),'3133-3145,3720-3740,5689-5701,5721-5801']])
byMod={r['module']:r for r in closure}
for r in order:
 if r['role']=='new':
  f=old/r['source']
  assert sha(f)==r['sha256']==known[r['source']] and blob(f)==r['git_blob']
  r['role']='retained'
  r['source']=str(f.resolve())
  byMod[r['module']]['source']=str(f.resolve())
 assert r['sha256']==byMod[r['module']]['source_sha256']
assert order[-1]['git_blob']=='0e4dcb5f4467615ee95801babfaef321b9173a34'
im=list(csv.reader(open('manifests/delta-imports.tsv'),delimiter='\t'))
assert sha(im[0][1])==closure[-1]['observed_olean_sha256']
ms=P('order').read_text().splitlines()+['AbelianAudit1795']
assert [r[0] for r in im]==['ForcedOneGuest1795']+ms
compiled=[['module','source_sha256','olean_sha256','strict_exit','kernel_exit','strict_log_sha256','kernel_log_sha256']]
for m,path,imports in im[1:]:
 role='check' if m==ms[-1] else 'new'
 f=P('checks' if role=='check' else 'src',m+'.lean')
 obj=P(path)
 assert sha(f)==sha(obj.with_suffix('.lean'))
 assert not re.search(r'\b(sorry|sorryAx|admit|native_decide|axiom|unsafe|partial|implemented_by|extern)\b',f.read_text())
 direct=re.findall(r'^import (\w+)',f.read_text(),re.M)
 assert direct==[x for x in imports.split(',') if x!='Init']==[closure[-1]['module']]
 rec=P('receipts',m+'.strict.log');ker=P('receipts',m+'.kernel.log')
 assert rec.read_text().startswith('+ lean -t0 -j2 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false ')
 assert rec.read_text().endswith('exit 0\n') and not re.search('error:|warning:',rec.read_text())
 assert ker.read_text()==f'leanchecker --verbose {m}\nreplaying {m}\nexit 0\n'
 compiled.append([m,sha(f),sha(obj),0,0,sha(rec),sha(ker)])
 order.append(dict(zip(order[0],[m,role,str(f),'-','-',blob(f),sha(f),','.join(direct)])))
 closure.append(dict(zip(closure[0],[str(len(closure)+1),m,'project',str(f),'-',sha(f),sha(obj),','.join(dict.fromkeys(imports.split(',')))])))
for t in (order,closure):
 idx={r['module']:i for i,r in enumerate(t)}
 assert len(idx)==len(t)
 for row in t:
  for imp in row['imports'].split(','):
   if imp in idx:assert idx[imp]<idx[row['module']]
assert set(r['module'] for r in order)==set(r['module'] for r in closure if r['package']=='project')
rows('manifests/ordered.tsv',order)
rows('manifests/closure.tsv',closure)
write('receipts/compiled.tsv',compiled)
log=P('receipts/AbelianAudit1795.strict.log').read_text().splitlines()
defs=table('manifests/delta.tsv')
assert len(defs)==37 and len(set(d['name'] for d in defs))==len(defs)
axioms=[['name','dependencies','print_line','check_line','axiom_line']]
for d in defs:
 name=d['name']
 printLine=next(i for i,v in enumerate(log,1) if v.startswith(d['kind']+' '+name+'.{') or v.startswith(d['kind']+' '+name+' '))
 chk=next((i for i,v in enumerate(log,1) if v.lstrip('@').startswith(name+'.{') or v.lstrip('@').startswith(name+' :')),0)
 assert chk or d['kind']=='def',name
 line=next(i for i,v in enumerate(log,1) if v.startswith("'"+name+"' "))
 a=re.sub(r'\.\{[^{}]+\}','',log[line-1])
 if a.endswith('does not depend on any axioms'):dep=[]
 else:dep=re.search(r'depends on axioms: \[([^\]]+)\]',a)[1].split(', ')
 assert set(dep)<={'propext','Classical.choice','Quot.sound'}
 axioms.append([name,','.join(dep) or 'none',printLine,chk or '-',line])
write('receipts/axioms.tsv',axioms)
for m in ms:
 write('receipts/'+m+'.axioms.tsv',[axioms[0]]+[v for d,v in zip(defs,axioms[1:]) if P(d['source']).stem==m])
def summary(t):
 data=b''.join(P(r['source']).read_bytes() for r in t)
 return [len(t),len(data),hashlib.sha256(data).hexdigest()]
ts=[['scope','files','bytes','sha256']]
for scope,t in [('new proofs',order[-5:-1]),('new proofs and fresh client',order[-5:]),('all project sources',order)]:
 ts.append([scope]+summary(t))
write('manifests/sources.tsv',ts)
write('manifests/inherited.tsv',[['depot','original_manifest','sha256']]+[['IU1795truth',p,sha(old/p)] for p in ['SHA256SUMS','manifests/ordered.tsv','manifests/closure.tsv','receipts/compiled.tsv','receipts/versions.log','receipts/ForcedOneGuest1795.strict.log','receipts/ForcedOneGuest1795.kernel.log']])
print(len(order),len(closure),Counter(d['kind'] for d in defs),Counter(r[1] for r in axioms[1:]))
print(P('manifests/sources.tsv').read_text())
