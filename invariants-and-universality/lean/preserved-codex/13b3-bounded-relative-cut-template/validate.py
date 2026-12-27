from preflight import Path, pins, rows, read, digest, sha, blob, req, csv, re, mods
n='IUActualRelativeCutTemplate'
src='src/'+n+'.lean'
obj='out/'+n+'.olean'
b=read(src)
assert len(b)==135850 and len(b.splitlines())==2704 and b.endswith(b'\n') and b'\r' not in b
assert blob(b)=='ca3dc2a0604579d8d37bbdd529994ae6197fabfc'
assert sha(b)=='e9232959504e6e8b6eb72fb278778c975c8b4b8046dace6e33a83c2d042a8f43'
req(obj,'891d13d13e5986d998212cc3de382da47800f1eb99b7dd2f1551d1cd7819ca06')
assert re.findall(r'^import ([\w.]+)',b.decode(),re.M)==[mods[-1]]
assert not re.search(r'\b(?:sorry|admit|axiom|unsafe|set_option|opaque|implemented_by)\b',re.sub(r'/-.*?-/','',b.decode(),flags=re.S))
pre,s,k,a=[read('evidence/'+l+'.log').decode() for l in ['preflight','strict','kernel','audit']]
for log in (pre,s,k,a):
 assert log.endswith('exit 0\n') and not re.search(r'^exit (?!0\b)|warning:|error:|sorryAx',log,re.M)
 assert log.count('\nexit 0\n')==len(re.findall(r'^\$ ',log,re.M))
for log in (s,k,a):
 assert all(v in log for v in [digest(src),digest(obj),rows[-1]['sha256'],rows[-1]['object_sha256'],digest('preflight.py'),digest('evidence/preflight.log')])
 assert all(v in log for p,v in pins.items() if p.startswith(('../skolem/','../addition/','../multiplication/','../addresses/','../width/','../dual/','../param/','../family/','../pHistory/','../class/','../interpreted/','../tail/','../history/')))
assert all(digest(rows[-2][t]) in log for t in ('source','object') for log in (s,k,a))
assert all(digest(rows[-3][t]) in log for t in ('source','object') for log in (s,k,a))
assert all(digest(rows[-4][t]) in log for t in ('source','object') for log in (s,k,a))
assert all(digest(rows[-5][t]) in log for t in ('source','object') for log in (s,k,a))
assert all(digest(rows[-6][t]) in log for t in ('source','object') for log in (s,k,a))
assert all(digest(rows[i][t]) in log for i in (-12,-11,-10,-9,-8,-7,7,8,12,3,5) for t in ('source','object') for log in (s,k,a))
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
assert len(ax)==len(set(wanted))==189==len(re.findall(r'^(?:theorem|def|abbrev) ',b.decode(),re.M))
assert [name for name,_ in ax]==wanted
expand=re.findall(r'^#print (IU\..+)$',read('evidence/audit.lean').decode(),re.M)
assert expand==wanted
reported=re.findall(r'^(?:@\[reducible\] )?(def|theorem) (IU\.CardinalFoundation\.CutTemplate\.\w+)',a,re.M)
assert [v for _,v in reported]==wanted and sum(t=='theorem' for t,_ in reported)==112
assert [n for _,n in reported]==['IU.CardinalFoundation.CutTemplate.'+n for n in re.findall(r'^(?:theorem|def|abbrev) (\w+)',b.decode(),re.M)]
assert a.count('World.packedSkolemCuts.')==1
assert all(k in a for k in ('Bank.eval_before.', 'LevelObservation.functional_replacement.', 'LevelObservation.separation.', 'Inside.satisfaction.', 'Inside.Extract.unique.', 'Inside.iso_unique.', 'Inside.syntaxMap.', 'Inside.internal_laws.', 'Bank.remarkable.', 'Bank.ordinal_initial.', 'Inside.hullStages_mem.'))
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
print('All 26 modules authenticated. Strict 0 native 0 named replay 0 audit 0')
print(len(ax),'names. Expanded',len(expand),'. Combined axioms',sorted(all_ax))
for p in ['preflight.log','strict.log','kernel.log','audit.lean','audit.log','axioms.tsv','ordered.tsv']:print(p,digest('evidence/'+p))
