import csv, hashlib, re
from pathlib import Path
def read(p):return Path(p).read_bytes()
def sha(p):return hashlib.sha256(read(p)).hexdigest()
def git(p):
 b=read(p)
 return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def tsv(p,l):Path(p).write_text(''.join('\t'.join(map(str,x))+'\n' for x in l))
m='../template/evidence/ordered.tsv'
assert sha(m)=='2845f6a58cd973e128f4c68877e5f7a42b291a1351305432d70767acf5ec7d69'
assert sha('../template/SHA256SUMS')=='509240003d980bac12ed6409ba0abd2693e98fbd4d082c6e28d1bcc1fad765f0'
rows=list(csv.reader(Path(m).open(),delimiter='\t'))
assert len(rows)==27
p=rows[-1]
p[7]='shalunov/math@fd5bd4c3f38b8f17d3a936218ebc4e7fdb6a8395:invariants-and-universality/lean/preserved-codex/13b3-bounded-relative-cut-template/'+p[5]
p[5]='../template/'+p[5];p[6]='../template/'+p[6]
assert p[3]=='ca3dc2a0604579d8d37bbdd529994ae6197fabfc'
assert rows[-2][3]=='df66ca66be8e783d6ea86da32103248664e5c9b0'
seen=set()
for name,k,h,b,obj,s,o,origin,imp in rows[1:]:
 assert origin.startswith("shalunov/math@") and origin.endswith('/'+name+'.lean'),(name,origin)
 assert int(k)==len(read(s)) and sha(s)==h and git(s)==b and sha(o)==obj,name
 assert not imp or all(x in seen for x in imp.split(',')),name
 seen.add(name)
mods=["IUActualSharpLevels","IUActualSharpHeights","IUActualSharpCriterion","IUActualSharpValidation","IUActualSharpSet","IUActualSharpCertificate","IUActualAllSetSharp"]
audits=[['module','declaration','axioms']]
receipts=[['module','lines','declarations','theorems','strict','kernel','audit','strict_sha','kernel_sha','audit_sha']]
assert {x.stem for x in Path('src').glob('*')}==set(mods)
for name in mods:
 s='src/'+name+'.lean';o='out/'+name+'.olean'
 b=read(s);src=b.decode()
 assert src.endswith('\n') and '\r' not in src and not re.search(r'\b(?:sorry|sorryAx|admit|unsafe|axiom|implemented_by|opaque|set_option|native_decide)\b',re.sub(r'/-.*?-/','',src,flags=re.S))
 assert re.findall(r'^import ([\w.]+)',src,re.M)==[rows[-1][0]]
 d='evidence/'+name+'/'
 pre,strict,kernel,audit=[read(d+n+'.log').decode() for n in ['preflight','strict','kernel','audit']]
 for log in [pre,strict,kernel,audit]:
  assert log.endswith('exit 0\n') and not re.search(r'^exit (?!0\b)|warning:|error:|sorryAx',log,re.M),name
  assert len(re.findall(r'^exit 0$',log,re.M))==len(re.findall(r'^\$ ',log,re.M)),name
 for log in [strict,kernel,audit]:
  assert all(i in log for i in [sha(s),sha(o),sha(m),sha(d+'preflight.log'),p[2],p[4],rows[-1][2],rows[-1][4]]),name
 assert 'Lean (version 4.35.0' in pre and 'mathlib4-56a005855ea17e0b0958f73ec801ae140b0a1679' in pre
 assert git(s) in strict and str(Path(rows[-1][6]).resolve())+'\n' in strict
 assert 'leanc -c out/'+name+'.c -o out/'+name+'.o' in strict
 for ext in ['olean','c','o','ilean']:assert sha('out/'+name+'.'+ext) in strict
 for log in [strict,audit]:
  assert 'lean -t0 -DautoImplicit=false -DrelaxedAutoImplicit=false -Ddebug.skipKernelTC=false -DwarningAsError=true' in log
 assert re.findall(r'^replaying (.*)$',kernel,re.M)==[name] and 'leanchecker --verbose '+name in kernel
 assert sha(d+'strict.log') in kernel and sha(d+'kernel.log') in audit and sha(d+'audit.lean') in audit
 names=['IU.CardinalFoundation.Silver.'+j for j in re.findall(r'^(?:theorem|def|abbrev|lemma) ([\w.]+)',src,re.M)]
 ax=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",audit,re.M)
 assert [x for x,_ in ax]==names
 assert names==re.findall(r'^#print (IU\..+)$',read(d+'audit.lean').decode(),re.M)
 reported=re.findall(r'^(?:@\[[^]]+\] )?(?:def|theorem) (IU\.CardinalFoundation\.Silver\.\w+)',audit,re.M)
 assert reported==names,(name,set(names)-set(reported))
 for x,items in ax:
  deps={i.strip() for i in re.sub(r'\.\{[^}]*\}','',items).split(',') if i.strip()}
  assert deps<={'propext','Classical.choice','Quot.sound'},(name,x,deps)
  audits.append([name,x,', '.join(sorted(deps))])
 rows.append([name,len(b),sha(s),git(s),sha(o),s,o,'new-local',rows[-1][0]])
 receipts.append([name,len(src.splitlines()),len(names),len(re.findall(r'^theorem ',src,re.M)),0,0,0,sha(d+'strict.log'),sha(d+'kernel.log'),sha(d+'audit.log')])
 print(name,len(b),git(s),sha(s),sha(o),len(names))
assert 'geo_card_l_initial' in audit and 'candidate_iff' in audit
tsv('evidence/ordered.tsv',rows)
tsv('evidence/receipts.tsv',receipts)
tsv('evidence/axioms.tsv',audits)
print('public',len(seen),'new',len(mods),'bytes',sum(x[1] for x in rows[-len(mods):]),'audit',len(audits)-1,'theorems',sum(j[3] for j in receipts[1:]))
print('verified source, imports, objects, strict compiler, native, named replays, fresh readback, expanded declarations and exact axiom sets')
