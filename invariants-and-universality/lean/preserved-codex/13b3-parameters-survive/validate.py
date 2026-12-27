import csv, hashlib, re, sys, json
from pathlib import Path
def read(p):return Path(p).read_bytes()
def sha(p):return hashlib.sha256(read(p)).hexdigest()
def git(p):
 b=read(p)
 return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def tsv(p,l):Path(p).write_text(''.join('\t'.join(map(str,x))+'\n' for x in l))
m='../sharp/evidence/ordered.tsv'
assert sha(m)=='d53f550e53b5bc6f3efa39ad3eb9dca26d5052a2a33795f07fc095705a051cca'
assert sha('../sharp/SHA256SUMS')=='2e98ced3878a5258f3cb4b894b4fc567b92b1f5704a3509348af68c5ea1ac807'
assert sha('providers/SHA256SUMS')=='8c108b4d402bdcf2e62ddfce79389513dfe7e56dcd06a66826be1393c2dd7552'
rows=list(csv.reader(Path(m).open(),delimiter='\t'))
assert len(rows)==34
pin="a85fb33337f60614bc3a2d5ea1caaa3f3f80f776"
book="shalunov/math@"+pin+":invariants-and-universality/lean/"
for row in rows[-7:]:
 row[7]=book+'preserved-codex/13b4-whole-all-set-sharp/'+row[5]
 row[5]='../sharp/'+row[5];row[6]='../sharp/'+row[6]
for n in ['IUActualGroundForcing','IUValuation','IUCheckGround','IUInternalEq','IUAtomicTruth','IUDecisions']:
 s='providers/src/'+n+'.lean';o='providers/out/'+n+'.olean'
 log=read('providers/'+n+'.log').decode()
 origin=book+'verified/components/actual-ground-forcing/'+n+'.lean'
 assert all(t in log for t in [origin,git(s),sha(s),sha(o),'exit 0','Lean (version 4.35.0','lean -t0 -Ddebug.skipKernelTC=false'])
 rows.append([n,len(read(s)),sha(s),git(s),sha(o),s,o,origin,','.join(re.findall(r'^import (IU\w+)',read(s).decode(),re.M))])
seen={}
for row in rows[1:]:
 name,k,h,b,obj,s,o,origin,imp=row
 assert origin.startswith('shalunov/math@') and origin.endswith('/'+name+'.lean'),(name,origin)
 assert int(k)==len(read(s)) and sha(s)==h and git(s)==b and sha(o)==obj,name
 assert not imp or all(x in seen for x in imp.split(',')),name
 seen[name]=row
pub=len(seen)
decls=[['module','declaration','axioms']]
receipts=[['module','lines','declarations','theorems','strict','kernel','audit','strict_sha','kernel_sha','audit_sha']]
def imports(n):return re.findall(r'^import ([\w.]+)',read('src/'+n+'.lean').decode(),re.M)
todo={f.stem for f in Path('src').glob('*.lean') if len(sys.argv)==1 or Path('evidence/'+f.stem+'/audit.log').exists()}
mods=[]
while todo:
 m1=sorted(n for n in todo if all(i in seen or i in mods for i in imports(n)))
 assert m1,todo
 todo.difference_update(m1)
 mods+=m1
for name in mods:
 s='src/'+name+'.lean';o='out/'+name+'.olean'
 b=read(s);src=b.decode()
 assert src.endswith('\n') and '\r' not in src and not re.search(r'\b(?:sorry|sorryAx|admit|unsafe|axiom|implemented_by|opaque|native_decide)\b',re.sub(r'/-.*?-/','',src,flags=re.S))
 deps=imports(name);assert deps
 d='evidence/'+name+'/'
 pre,strict,kernel,audit=[read(d+n+'.log').decode() for n in ['preflight','strict','kernel','audit']]
 for log in [pre,strict,kernel,audit]:
  assert log.endswith('exit 0\n') and not re.search(r'^exit (?!0\b)|warning:|error:|sorryAx',log,re.M),name
  assert len(re.findall(r'^exit 0$',log,re.M))==len(re.findall(r'^\$ ',log,re.M)),name
 for log in [strict,kernel,audit]:
  assert all(i in log for i in [sha(s),sha(o),sha(m),sha(d+'preflight.log'),sha('../sharp/SHA256SUMS'),sha('providers/SHA256SUMS')]+[seen[j][q] for j in deps for q in (2,4)]),name
 assert 'Lean (version 4.35.0' in pre and 'mathlib4-56a005855ea17e0b0958f73ec801ae140b0a1679' in pre
 assert git(s) in strict 
 for j in deps: assert str(Path(seen[j][6]).resolve())+'\n' in strict,(name,j)
 assert 'leanc -c out/'+name+'.c -o out/'+name+'.o' in strict
 for ext in ['olean','c','o','ilean']:assert sha('out/'+name+'.'+ext) in strict
 for log in [strict,audit]:
  assert 'lean -t0 -DautoImplicit=false -DrelaxedAutoImplicit=false -Ddebug.skipKernelTC=false -DwarningAsError=true' in log
 assert re.findall(r'^replaying (.*)$',kernel,re.M)==[name] and 'leanchecker --verbose '+name in kernel
 assert sha(d+'strict.log') in kernel and sha(d+'kernel.log') in audit and sha(d+'audit.lean') in audit
 names=re.findall(r'^#print (IU\..+)$',read(d+'audit.lean').decode(),re.M)
 clean=re.sub(r'/-.*?-/','',src,flags=re.S)
 assert all(re.fullmatch(r'set_option maxHeartbeats [1-9]\d*',v) for v in re.findall('^set_option.*$',clean,re.M))
 sn=re.findall(r'^(?:theorem|def|abbrev|lemma|structure) ([\w.]+)',clean,re.M)
 assert len(names)==len(sn) and all(t.endswith('.'+z) for t,z in zip(names,sn))
 ax=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",audit,re.M)
 assert [x for x,_ in ax]==names
 assert names==re.findall(r'^#print (IU\..+)$',read(d+'audit.lean').decode(),re.M)
 reported=re.findall(r'^(?:@\[[^]]+\] )?(?:def|theorem|structure) (IU\.CardinalFoundation\.Survival(?:\.\w+)+)',audit,re.M)
 assert reported==names,(name,set(names)-set(reported))
 for x,items in ax:
  axiomset={i.strip() for i in re.sub(r'\.\{[^}]*\}','',items).split(',') if i.strip()}
  assert axiomset<={'propext','Classical.choice','Quot.sound'},(name,x,axiomset)
  decls.append([name,x,', '.join(sorted(axiomset))])
 rows.append([name,len(b),sha(s),git(s),sha(o),s,o,'new-local',','.join(deps)])
 seen[name]=rows[-1]
 receipts.append([name,len(src.splitlines()),len(names),len(re.findall(r'^theorem ',src,re.M)),0,0,0,sha(d+'strict.log'),sha(d+'kernel.log'),sha(d+'audit.log')])
 print(name,len(b),git(s),sha(s),sha(o),len(names))
if len(sys.argv)==1:
 assert 'IU.CardinalFoundation.Survival.geo_card_l_force' in [x[1] for x in decls]
 tsv('evidence/ordered.tsv',rows)
 tsv('evidence/receipts.tsv',receipts)
 tsv('evidence/axioms.tsv',decls)
print('public',pub,'new',len(mods),'bytes',sum(x[1] for x in rows[-len(mods):]),'audit',len(decls)-1,'theorems',sum(j[3] for j in receipts[1:]))
print('verified source, imports, objects, strict compiler, native, named replays, fresh readback, expanded declarations and exact axiom sets')
