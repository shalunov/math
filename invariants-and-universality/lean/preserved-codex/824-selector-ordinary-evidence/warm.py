from pathlib import Path as P
import hashlib,json,re,subprocess
z=P('{original-workspace-root}/IU824')
b=P('{original-workspace-root}/scratch/brief')
book=b/'book/invariants-and-universality'
s=book/'lean/preserved-codex/16410-scoped/CohenModel.lean'
h=lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
blob=lambda f: hashlib.sha1(b'blob '+str(f.stat().st_size).encode()+b'\0'+f.read_bytes()).hexdigest()
assert blob(s)=='cb3a1ef6538eeb0a4e4013d41cacaff9e6c59fd9'
assert blob(book/'Source/InvariantChoice.tex')=='2cc034353cd9a50c6549fd7924becdadce71f143'
assert (b/'Candidate.lean').stat().st_size==4773 and h(b/'Candidate.lean')=='e0a3403299d748c6a8c8ffebe15465c32ae0ec9d9f70c61638e70a7d25b2e9e4'
r=z/'clean/receipts'
j=json.loads((r/'manifest.json').read_text())
assert j['compiler_sha256']==h(P('{original-workspace-root}/toolchain/bin/lean')) and j['checker_sha256']==h(P('{original-workspace-root}/toolchain/bin/leanchecker'))
by={t['module']:t for t in j['modules']}
assert len(by)==25 and len(list((z/'src').glob('*.lean')))==22
for m,e in by.items():
 f={'CohenModel':s,'Candidate':b/'Candidate.lean'}.get(m,z/'src'/(m+'.lean'))
 o={'Init':P('{original-workspace-root}/toolchain/lib/lean/Init.olean'),'CohenModel':b/'obj/CohenModel.olean'}.get(m,z/'clean/obj'/(m+'.olean'))
 assert h(o)==e['object_sha256'],m
 if m!='Init': assert h(f)==e['source_sha256'],m
 if m in ['Init','CohenModel']:continue
 for v,d in e['imports'].items():assert by[v]['object_sha256']==d,(m,v)
 for l in ['compiler','deps']+(['kernel'] if m!='Candidate' else []):
  raw=(r/(m+'.'+l+'.log')).read_text()
  assert raw.endswith('exit 0\n')
  if l=='compiler':assert '-t0' in raw and '-DwarningAsError=true' in raw
  if l=='kernel':assert 'replaying '+m+'\n' in raw
t=(r/'Inspect824.log').read_text()
assert t.endswith('exit 0\n') and "Brief824.internal_transfer." in t
names=re.findall(r'^#print axioms (.+)$',(r/'Inspect824.lean').read_text(),re.M)
assert len(names)==213
for name in names:
 a=re.search("^'"+re.escape(name)+"' (?:does not depend on any axioms|depends on axioms: \\[([^\\]]*)\\])$",t,re.M)
 assert a and set((a.group(1) or '').split(', '))<={'','propext','Classical.choice.{u}','Quot.sound.{u}'}
ml=P('{original-workspace-root}/math/invariants-and-universality/lean/.lake/packages/mathlib')
assert subprocess.check_output(['git','-C',str(ml),'rev-parse','HEAD']).strip()==b'56a005855ea17e0b0958f73ec801ae140b0a1679'
print("22/22 warm modules and receipts, 213 theorem audits, original candidate, nominal import, print and pins OK",h(r/'manifest.json'))
