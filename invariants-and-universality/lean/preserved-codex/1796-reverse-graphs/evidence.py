from manifest_inputs import *
audit='AuditReverse1796'
proofs=['GraphRecovery1796','DenseGraph1796','DenseReceiver1796']
files=proofs+[audit]
readout=P('logs/AuditReverse1796.log').read_text()
assert 'Environment trust level 0\n' in readout
assert 'Standard axiom audit passed on 11 declarations in 3 new proof modules.' in readout
env=re.findall(r'(?m)^Reachable module (\S+) imports (.*)$',readout)
assert len(env)==4474 and [m for m,_ in env[-3:]]==proofs
seen=set()
for m,d in env:
 assert m not in seen and (not d or set(d.split(','))<=seen)
 seen.add(m)
assert set(external)<=seen and len(seen&old.keys())==276
assert not ({'OrdinaryReadout1796','AuditOrdinary1796'}&seen)
assert (seen-old.keys()-external.keys())==set(proofs)
write('manifest/imported-objects.tsv','order module olean_imports',([i,m,d] for i,(m,d) in enumerate(env,1)))
rows=[]
checks=[]
edges=[]
for m,d in env+[(audit,None)]:
 if m in external:continue
 if m in old:
  prev=old[m]
  src=(o/prev['path']).resolve()
  origin='retained/'+prev['origin']
  provider,commit=prev['provider_path'],prev['git_commit']
 else:
  assert m in files,m
  src=P('src')/(m+'.lean')
  origin='audit' if m==audit else 'proof'
  provider,commit=str(src),''
 deps=re.findall(r'(?m)^(?:public )?import\s+([\w.]+)',src.read_text())
 if d is not None:assert deps==[k for k in d.split(',') if k!='Init'],(m,deps)
 for index,n in enumerate(deps,1):edges.append([m,index,n])
 fsha=sha(src);fblob=gitblob(src);x=obj(m);xsha=sha(x)
 row=[m,origin,str(src),provider,commit,fblob,src.stat().st_size,len(src.read_bytes().splitlines()),fsha,str(x),x.stat().st_size,xsha,','.join(deps)]
 rows.append(row)
 if m in old:
  assert (fsha,fblob,xsha,str(x),','.join(deps))==tuple(prev[k] for k in ['source_sha256','git_blob','object_sha256','object_path','direct_imports']),m
  continue
 compiler=P('logs')/(m+'.log')
 kernel=P('logs')/(m+'.kernel')
 strict=compiler.read_text()
 assert strict.startswith(f'+ lean --trust=0 -j2 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o {x} {m}.lean\n')
 assert strict.endswith('exit 0\n') and not re.search('sorryAx|warning:|error[:(]',strict)
 assert kernel.read_text()==f'+ leanchecker -v {m}\nreplaying {m}\nexit 0\n'
 assert not re.search(r'\b(?:sorry|admit|axiom|unsafe)\b',src.read_text()) or m==audit
 checks.append([m,fsha,xsha,0,0,str(compiler),sha(compiler),str(kernel),sha(kernel)])
assert len(rows)==280 and [r[0] for r in rows[-4:]]==files
head='module origin path provider_path git_commit git_blob bytes lines source_sha256 object_path object_bytes object_sha256 direct_imports'
write('manifest/replay-order.tsv',head,rows)
write('manifest/new-source.tsv',head,rows[-4:])
write('manifest/direct-imports.tsv','module index explicit_import',edges)
write('receipts/checks.tsv','module source_sha256 object_sha256 compiler_exit kernel_exit compiler_log compiler_log_sha256 kernel_log kernel_log_sha256',checks)
decls={n:(m,' '.join(a.split())) for m,n,a in re.findall(r'(?m)^Checked declaration (\S+) (\S+) \[([^\]]+)\]',readout)}
theorems={m.group(1):(m.group(2),readout.count('\n',0,m.start())+1) for m in re.finditer(r"(?m)^'([^']+)' depends on axioms: \[([^\]]+)\]",readout)}
allowed='propext, Classical.choice, Quot.sound'
assert len(decls)==11 and len(theorems)==10 and theorems.keys()<=decls.keys()
assert all(a==allowed and m in proofs for m,a in decls.values())
assert all(a==allowed for a,i in theorems.values())
write('receipts/axioms.tsv','module theorem axioms audit_log line',([decls[n][0],n,a,'logs/AuditReverse1796.log',i] for n,(a,i) in theorems.items()))
write('receipts/declarations.tsv','module declaration axioms',([m,n,a] for n,(m,a) in sorted(decls.items())))
for f in ('pins.tsv','print.tsv'):
 content=(meta/f).read_text().splitlines()
 write('manifest/'+f,content[0],(s.split('\t') for s in content[1:]))
print('Totals',len(env)+1,'including audit',len(rows),'project',len(external),'external',len(decls),'new declarations')
for row in rows[-4:]:print(*row)
