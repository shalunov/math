from dependencies import *
from collections import defaultdict
audit='AuditOrdinary1796'
out=P('logs/'+audit+'.log').read_text()
assert 'Standard axiom audit passed on 304 declarations across all 31 new proof modules.' in out
assert out.endswith('exit 0\n') and not re.search('sorryAx|warning:|error:',out)
reach=re.findall('(?m)^Reachable module (.*)$',out)+[audit]
assert len(reach)==len(set(reach))==4479
fresh={p.stem:p for p in P('src').glob('*.lean')}
old={m:v for m,v in warm.items() if v['origin']!='audit'}
assert set(reach)==set(ext)|set(old)|set(used)|set(fresh)
assert len(old)==211 and len(used)==41 and len(fresh)==32
assert warm['EmbeddingReadout1796']['git_blob']=='25cac68d3a1b3ae7f520e2f1f9ca15bdc1ccee23'
assert proofs['IUOrdinarySets1794']['git_blob']=='6a2257b457e7085cc115328f19b5b969d8715f1d'
assert proofs['InternalModel1794']['git_blob']=='b8708c2c895161325d09c2e66406cef11a76cdf7'
def gitblob(r,c,p):return cmd('git','-C',r,'rev-parse',c+':'+str(p))
published=defaultdict(list)
for r in csv.DictReader(open(o/'manifests/imports.tsv'),delimiter='\t'):published[r['module']].append(r['imports'])
def imports(f):return re.findall(r'(?m)^(?:public )?import\s+([\w.]+)',f.read_text())
match=[]
for m,r in proofs.items():
 pp=r['published_source']
 assert gitblob(root,pin,pp)==r['git_blob']
 if m in old:
  a=old[m]
  assert a['source_sha256']==r['source_sha256'] and a['git_blob']==r['git_blob'] and a['object_sha256']==r['original_object_sha256'],m
  status='identical warm provider'
 else:
  f=root/pp
  assert sh(f)==r['source_sha256'] and cmd('git','hash-object',f)==r['git_blob']
  status='built missing import' if m in used else 'not imported'
  if m in used:assert sh(obj(m))==r['original_object_sha256'],m
 if m in old or m in used:
  assert r['source_sha256']==don[m]['sha256'] and r['original_object_sha256']==don[m]['olean_sha256']
  assert imports(prev/old[m]['path'] if m in old else root/pp)==published[m],m
 match.append([m,status,pin,pp,r['git_blob'],r['source_sha256'],r['original_object_sha256']])
write('manifest/provider-comparison.tsv','module status public_commit published_source git_blob source_sha256 public_object_sha256',match)
print('public nominal bindings',Counter(v[1] for v in match))
printrow=next(csv.DictReader(open(prev/'manifest/print.tsv'),delimiter='\t'))
assert gitblob('../source',printrow['commit'],printrow['path'])==printrow['blob']
assert hashlib.sha256(subprocess.check_output(['git','-C','../source','show',printrow['commit']+':'+printrow['path']])).hexdigest()==printrow['sha256']
write('manifest/print.tsv',' '.join(printrow),[printrow.values()])
repo={'20c85d4946d403a572a096174cfb6f3b859b6839':'../Join1796/public','25a08127b880ccd394e519f2bf9a79f6ecb13a41':'../Internal1796/donor',pin:root}
rows=[];logs=[];comp=[];new=[];thms={};direct=[];seen=set()
for m in reach:
 if m in ext:
  seen.add(m);continue
 if m in old:
  r=old[m];src=prev/r['path'];origin='warm/'+r['origin'];provider=r['provider_path'];commit=r['git_commit']
 elif m in used:
  provider=proofs[m]['published_source'];src=root/provider;origin='public/'+src.parts[-3];commit=pin
 else:
  src=fresh[m];origin='audit' if m==audit else 'proof';provider=str(src);commit=''
 deps=imports(src)
 assert set(deps)<=seen,(m,set(deps)-seen)
 if m in old:assert ','.join(deps)==r['direct_imports'],m
 seen.add(m)
 direct.extend([m,j,d] for j,d in enumerate(deps,1))
 f=sh(src);g=cmd('git','hash-object',src);x=obj(m);v=sh(x)
 if commit:assert gitblob(repo[commit],commit,provider)==g
 row=[m,origin,str(src),provider,commit,g,src.stat().st_size,len(src.read_bytes().splitlines()),f,str(x),x.stat().st_size,v,','.join(deps)]
 rows.append(row)
 if m in old:continue
 c=P('logs')/(m+'.log');s=c.read_text()
 assert s.startswith('+ lean --trust=0 -j2 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false ') and s.endswith('exit 0\n')
 assert 'warning:' not in s and 'error:' not in s
 if m in used:
  comp.append([m,f,v,'0',str(c),sh(c)]);continue
 new.append(row)
 kernel=P('logs')/(m+'.kernel')
 assert kernel.read_text()==f'+ leanchecker -v {m}\nreplaying {m}\nexit 0\n',m
 logs.append([m,f,v,0,0,str(c),str(kernel),sh(c),sh(kernel)])
 if m!=audit:
  assert not re.search(r'\b(?:sorry|admit|axiom|unsafe)\b',src.read_text())
  for n in re.findall(r'(?m)^(?:theorem|lemma) ([^ ]+)',src.read_text()):thms['IU1796.OrdinaryGroups.'+n]=m
assert len(rows)==284 and len(new)==32 and rows[-1][0]==audit
head='module origin path provider_path git_commit git_blob bytes lines source_sha256 object_path object_bytes object_sha256 direct_imports'
write('manifest/replay-order.tsv',head,rows)
write('manifest/new-source.tsv',head,new)
write('manifest/direct-imports.tsv','module index import',direct)
write('manifest/reachable.tsv','index module',enumerate(reach,1))
write('receipts/checks.tsv','module source_sha256 object_sha256 compiler_exit kernel_exit compiler_log kernel_log compiler_log_sha256 kernel_log_sha256',logs)
write('receipts/import-compilation.tsv','module source_sha256 object_sha256 compiler_exit compiler_log compiler_log_sha256',comp)
ax=dict(re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]",out,re.M))
ax.update({n:'none' for n in re.findall(r"^'([^']+)' does not depend on any axioms",out,re.M)})
assert set(ax)==set(thms) and len(ax)==114 and set(ax.values())=={'none','propext, Classical.choice, Quot.sound'}
write('receipts/axioms.tsv','module theorem axioms',([v,n,ax[n]] for n,v in thms.items()))
write('manifest/pins.tsv','package revision',sorted({(r['package'],r['commit']) for r in ext.values()}|{('shalunov/math',c) for c in repo}|{('shalunov/math print',printrow['commit'])}))
prov=[]
for p in [prev/'manifest/replay-order.tsv',prev/'manifest/external.tsv',prev/'manifest/print.tsv',o/'SOURCE-DELIVERY.tsv',*(o/'manifests').glob('*.tsv*'),*(i/'manifests').glob('*.tsv')]:
 g=cmd('git','hash-object',p)
 if p.is_relative_to(root):assert gitblob(root,pin,p.relative_to(root))==g
 prov.append([str(p),p.stat().st_size,sh(p),g])
write('manifest/input-manifests.tsv','path bytes sha256 git_blob',sorted(prov))
print('verified',len(reach),'reachable',len(rows),'project',len(direct),'edges')
print('axioms',Counter(ax.values()))
for s in ('proof','audit'):
 print(s,sum(r[6] for r in rows if r[1]==s),'bytes',sum(r[7] for r in rows if r[1]==s),'lines')
for r in new[-2:]:print(*r)
