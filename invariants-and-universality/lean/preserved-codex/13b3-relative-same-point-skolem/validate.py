from preflight import Path, pins, rows, read, digest, sha, blob, req, csv, re, mods
n='IUActualRelativeSamePointSkolem'
src='src/'+n+'.lean'
obj='out/'+n+'.olean'
b=read(src)
assert len(b)==8170 and len(b.splitlines())==155 and b.endswith(b'\n') and b'\r' not in b
assert blob(b)=='df66ca66be8e783d6ea86da32103248664e5c9b0'
assert sha(b)=='c9f331715347c1ade60623cf375e50ed95e453e889232291a155258b87c4b78a'
req(obj,'2f52ecee0621b4c6fe7536e1cbd66f5b66c6cc4b26ecc386f2e12044575bb945')
assert re.findall(r'^import ([\w.]+)',b.decode(),re.M)==[mods[-1]]
assert not re.search(r'\b(?:sorry|admit|axiom|unsafe|set_option|opaque|implemented_by)\b',re.sub(r'/-.*?-/','',b.decode(),flags=re.S))
pre,s,k,a=[read('evidence/'+l+'.log').decode() for l in ['preflight','strict','kernel','audit']]
for log in (pre,s,k,a):
 assert log.endswith('exit 0\n') and not re.search(r'^exit (?!0\b)|warning:|error:|sorryAx',log,re.M)
 assert log.count('\nexit 0\n')==len(re.findall(r'^\$ ',log,re.M))
for log in (s,k,a):
 assert all(v in log for v in [digest(src),digest(obj),rows[-1]['sha256'],rows[-1]['object_sha256'],digest('preflight.py'),digest('evidence/preflight.log')])
 assert all(v in log for p,v in pins.items() if p.startswith(('../addition/','../multiplication/','../addresses/','../width/','../dual/','../param/','../family/','../pHistory/','../class/','../interpreted/','../tail/','../history/')))
assert all(digest(rows[-2][t]) in log for t in ('source','object') for log in (s,k,a))
assert all(digest(rows[-3][t]) in log for t in ('source','object') for log in (s,k,a))
assert all(digest(rows[-4][t]) in log for t in ('source','object') for log in (s,k,a))
assert all(digest(rows[-5][t]) in log for t in ('source','object') for log in (s,k,a))
assert all(digest(rows[-6][t]) in log for t in ('source','object') for log in (s,k,a))
assert all(digest(rows[i][t]) in log for i in (-11,-10,-9,-8,-7,7,8,12,3) for t in ('source','object') for log in (s,k,a))
assert blob(b) in s and str(Path(rows[-1]['object']).resolve())+'\n' in s
assert 'Lean (version 4.35.0' in pre and 'mathlib4-56a005855ea17e0b0958f73ec801ae140b0a1679' in pre
assert 'leanc -c out/'+n+'.c -o out/'+n+'.o' in s
for ext in ('c','o','olean','ilean'):assert digest('out/'+n+'.'+ext) in s
for log in (s,a):
 assert 'lean -t0 -DautoImplicit=false -DrelaxedAutoImplicit=false -Ddebug.skipKernelTC=false -DwarningAsError=true' in log
assert re.findall(r'^replaying (.*)$',k,re.M)==[n] and 'leanchecker --verbose '+n in k
assert digest('evidence/strict.log') in k and digest('evidence/kernel.log') in a and digest('evidence/audit.lean') in a
ax=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",a,re.M)
wanted=re.findall(r'^#print axioms (.+)$',read('evidence/audit.lean').decode(),re.M)
assert len(ax)==len(set(wanted))==7==len(re.findall(r'^(?:theorem|def) ',b.decode(),re.M))
assert [name for name,_ in ax]==wanted
expand=re.findall(r'^#print (IU\..+)$',read('evidence/audit.lean').decode(),re.M)
assert len(expand)==6 and all('theorem '+name+'.{' in a for name in expand)
assert a.count('World.packedEarlyPoints.')==1
assert all(k in a for k in ('Bank.eval_before.', 'FunctionGraphs.closed.', 'LevelObservation.levelGraph.', 'LevelObservation.definableOrder.', 'SourceExpansion.tail.', 'SourceExpansion.unary.', 'SourceExpansion.bank.', 'Selectors.expand.', 'Selectors.exists_of_order.'))
assert all(k not in a for k in ('generate_bank.', 'LevelObservation.early_points.'))
all_ax=set()
for name,items in ax:
 all_ax.update(j.strip() for j in re.sub(r'\.\{[^}]*\}','',items).split(',') if j.strip())
assert all_ax=={'propext','Classical.choice','Quot.sound'}
Path('evidence/axioms.tsv').write_text(''.join(name+'\t'+' '.join(items.split())+'\n' for name,items in ax))
rows.append(dict(zip(rows[0].keys(),[n,len(b),sha(b),blob(b),digest(obj),src,obj,'new-local',mods[-1]])))
with open('evidence/ordered.tsv','w') as f:
 w=csv.DictWriter(f,fieldnames=list(rows[0]),delimiter='\t',lineterminator='\n')
 w.writeheader()
 w.writerows(rows)
print('Source',n,len(b),len(b.splitlines()),sha(b),blob(b))
print('Only direct project import',mods[-1])
print('Object',digest(obj))
print('All 25 modules authenticated. Strict 0 native 0 named replay 0 audit 0')
print(len(ax),'names. Expanded',len(expand),'. Combined axioms',sorted(all_ax))
for p in ['preflight.log','strict.log','kernel.log','audit.lean','audit.log','axioms.tsv','ordered.tsv']:print(p,digest('evidence/'+p))
