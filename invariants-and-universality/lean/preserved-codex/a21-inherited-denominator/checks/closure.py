from pathlib import Path as P
from collections import Counter
from hashlib import sha256,sha1
import os,re,subprocess
os.chdir(P(__file__).resolve().parent.parent)
def sha(p):return sha256(P(p).read_bytes()).hexdigest()
def git(p):
 b=P(p).read_bytes()
 return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def manifest(p):
 pairs=[ln.split('  ',1) for ln in P(p).read_text().splitlines()]
 for h,name in pairs:assert sha(name)==h,name
 return {name:h for h,name in pairs}
def table(p):return [r.split('\t') for r in P(p).read_text().splitlines()]
def write(p,rows):
 with P(p).open('w') as out:
  for r in rows: print(*r,sep='\t',file=out)
src=manifest('source.sha256');obj=manifest('objects.sha256'); manifest('frozen.sha256')
order=P('checks/order').read_text().splitlines()
mods=P('modules-order').read_text().splitlines()
old=P('../Nested/modules-order').read_text().splitlines()
assert len(mods)==len(set(mods))==4533 and mods[:len(old)]==old
assert len(order)==len(set(order))==11 and set(mods[len(old):])==set(order)
assert [f'src/{m}.lean' for m in order]==list(src)
assert [f'verified/{m}.olean' for m in order]==list(obj)
assert set(src)=={str(f) for f in P('src').glob('*')}
providers=table('../Nested/providers.tsv')
objects=table('../Nested/provider-objects.tsv')
assert len(providers)==4523 and len(objects)==13471
assert [r[1] for r in providers[1:]]==old
tags=Counter(r[2] for r in providers[1:])
assert tags['smooth']==12 and tags['finite']==10 and tags['nested']==26
for i,m in enumerate(mods[len(old):],len(old)+1):
 providers.append([i,m,'denominator',m+'.lean',src['src/'+m+'.lean']])
 o=P('verified',m+'.olean')
 objects.append([i,m,'denominator',o.name,o.stat().st_size,obj[str(o)]])
write('providers.tsv',providers);write('provider-objects.tsv',objects)
pins=table('../Nested/pins.tsv')
for r in pins:
 if r[0]=='nested':r[2]='Nested/src'
pins.append(['denominator',sha('source.sha256'),'src'])
write('pins.tsv',pins)
seen={'NTNNestedFamily'}
decls=[]
lengths=[['index','module','lines','source_bytes','source_sha256','source_git_blob','olean_bytes','olean_sha256']]
for i,m in enumerate(order,1):
 p=P('src',m+'.lean');o=P('verified',m+'.olean');t=p.read_text()
 assert p.read_bytes().endswith(b'\n') and not re.search(r'\b(axiom|sorry|sorryAx|unsafe|admit|cheat|extern|native_decide|implemented_by|partial|opaque)\b|set_option|^#',t,re.M),m
 deps=re.findall('^import (\\S+)',t,re.M)
 assert deps and all(d in seen and mods.index(d)<mods.index(m) for d in deps)
 seen.add(m)
 ns=[]
 for ln in t.splitlines():
  if ln.startswith('namespace '):ns.append(ln.split()[1])
  if ln.startswith('end '):assert ln.split()[1]==ns.pop()
  if ln.startswith('theorem '):decls.append('.'.join(ns+[ln.split()[1]]))
 assert not ns
 comp=P('receipts/compiler-'+m+'.log').read_text()
 kern=P('receipts/kernel-'+m+'.log').read_text()
 assert comp.endswith('PASS compiler exit 0 '+m+'\n')
 assert kern.endswith('PASS kernel replay from imports exit 0 '+m+'\n')
 assert 'lean --trust=0 -j2 -DwarningAsError=true -o ../verified/'+o.name+' '+p.name in comp
 assert 'Lean (version 4.35.0' in comp and 'warning:' not in comp and 'error:' not in comp
 assert sha(p)+'  '+p.name in comp and sha(p)+'  '+p.name in kern
 assert sha(o)+'  ../'+str(o) in kern and 'replaying '+m in kern
 assert git(p)==subprocess.check_output(['git','hash-object','--no-filters',str(p)],text=True).strip()
 lengths.append([i,m,t.count('\n'),p.stat().st_size,sha(p),git(p),o.stat().st_size,sha(o)])
write('lengths.tsv',lengths)
named=P('receipts/named-kernel.log').read_text()
ax=P('receipts/axioms.log').read_text()
for path in ['source.sha256','objects.sha256','frozen.sha256','checks/order']:
 assert sha(path) in named and sha(path) in ax
assert sha('checks/NamedReplay.lean') in named and sha('checks/Axioms.lean') in ax
assert 'stock roots #[Init, NTNNestedFamily]' in named
assert 'replaying 269 distinct declarations, no added axioms or sorryAx uses' in named
assert named.endswith('PASS named kernel replay exit 0\n') and ax.endswith('PASS axiom reports exit 0\n')
assert 'error:' not in ax+named and 'warning:' not in ax+named and 'sorryAx' not in ax
assert re.findall('^input (\\S+),',named,re.M)==order
head='ToralAbC.Nested.Budget.inherited_denominator'
assert 'PASS Lean.Kernel.Environment.replay '+head+' type and proof match' in named
reports=re.findall("^'([^']+)' depends on axioms: \\[(.*?)\\]",ax,re.M)
assert sorted(n for n,_ in reports)==sorted(decls) and len(decls)==73
assert all(set(z.split(', '))<={'propext','Classical.choice','Quot.sound'} for _,z in reports)
assert dict(reports)[head]=='propext, Classical.choice, Quot.sound'
print('PASS',len(src),'strict new sources;',sum(r[3] for r in lengths[1:]),'bytes;',sum(r[2] for r in lengths[1:]),'lines')
print('PASS',len(mods),'source providers and',len(objects)-1,'object parts in observed order')
print('PASS kernel replay of 269 new declarations;',named.count('type and proof match'),'named type and proof comparisons; no provider replay')
print('PASS all',len(decls),'named axiom reports bound to original source/objects and frozen graph')
print('PASS',head,dict(reports)[head])
