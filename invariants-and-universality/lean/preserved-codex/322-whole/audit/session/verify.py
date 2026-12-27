from pathlib import Path as P
import csv,json,hashlib,re,os,collections,subprocess as sp
rec=P('receipts')
def hashfile(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def rows(p):return list(csv.DictReader(open(p),delimiter='\t'))
def rc(k):
 p=rec/(k+'.exit')
 assert int(p.read_text())==0,k
 assert (rec/(k+'.log')).exists(),k
 return 0
old=rows(rec/'inputs.tsv')
data={r['module']:r for r in old}
assert len(data)==302
loaded=rows(rec/'import-graph.tsv')
byname={r['module']:r for r in loaded}
assert len(loaded)==len(byname)
targets=(rec/'targets.txt').read_text().splitlines()
assert targets==['IU322InternalAD','IU322Whole']
assert set(data)|set(targets)<=byname.keys()
roots=list(map(P,os.environ['LEAN_PATH'].split(':')))
seen=set()
counts=collections.Counter()
with open(rec/'loaded-objects.tsv','w') as out, open('imports.tsv','w') as st:
 print('module','origin','relative_path','olean_sha256',sep='\t',file=out)
 print(*old[0].keys(),sep='\t',file=st)
 for m,r in byname.items():
  assert not re.search('IUR23|IU322FifteenRules',m,re.I),m
  actual=list(filter(None,r['direct_imports'].split(',')))
  assert set(actual)<=seen,(m,set(actual)-seen)
  seen.add(m)
  rel=m.replace('.','/')+'.olean'
  found=[root/rel for root in roots if (root/rel).is_file()]
  assert found and all(v.samefile(found[0]) for v in found),m
  o=found[0];h=hashfile(o)
  if m in data:
   entry=data[m]
   assert h==entry['olean_sha256']
   kind=entry['origin']
  elif m in targets:
   src=P(m+'.lean')
   imports=re.findall(r'^(?:(?:public|meta|all) )*import ([\w.]+)',src.read_text(),re.M)
   assert not re.search(r'\b(sorry|admit|axiom|unsafe|partial|native_decide|implemented_by|extern)\b',re.sub('/-.*?-/','',src.read_text(),flags=re.S))
   kind='target'
   entry=dict(zip(old[0].keys(),[m,kind,'new',src.name,sp.check_output(['git','hash-object',src]).decode().strip(),hashfile(src),h,','.join(imports)]))
   print(m,entry['source_sha256'])
  elif roots[-1] in o.parents:kind='stock'
  else:
   assert m.split('.')[0] in ['Mathlib','Batteries','Plausible','ProofWidgets','ImportGraph','Qq','Aesop','LeanSearchClient','Cli','Std','Lean'],m
   kind='mathlib-packages'
  counts[kind]+=1
  if m in data or m in targets:
   assert ','.join(x for x in actual if x!='Init')==entry['direct_source_imports'],m
   print(*entry.values(),sep='\t',file=st)
  print(m,kind,rel,h,sep='\t',file=out)
print('Loaded',len(loaded),'objects',dict(counts))
assert counts['preserved']==165 and counts['built']==137 and counts['target']==2
assert len(rows('imports.tsv'))==304
decl=rows(rec/'constants.tsv');edges=rows(rec/'edges.tsv')
assert all(n['kind']=='theorem' and set(n['axioms'].split(','))=={'Classical.choice','Quot.sound','propext'} for n in decl)
assert all(e['owner'] in seen for e in edges)
def refs(n):
 return {e['reference'] for e in edges if e['name']==n}
A='IU322.Internal.contracts_on_model'
B='IU322.Internal.printed_fifteen_rules_3_2_2_AD'
C='IU322.printed_fifteen_rules_3_2_2'
assert {'CE321.ordinal_projection_311','CE321.eqcanon_internal','IU311Internal.printed_canonical_3_1_1'}<=refs(A)
assert {A,'IU322.Internal.fifteen_of_internal_inputs'}<=refs(B)
assert {'IU322.printed_fifteen_rules_3_2_2_ZFC',B}<=refs(C)
assert set([A,B,C])=={r['name'] for r in decl}
print('Direct producer and receiver dependencies checked. All',len(edges),'references have owners.')
assert 'Matched ordinary clause' in (rec/'axioms.log').read_text()
assert 'skipped 0, project axioms 0' in (rec/'kernel.log').read_text()
assert 'skipped 0, missing 0' in (rec/'internal-empty.log').read_text()
assert 'replaying IU322Whole' in (rec/'stock.log').read_text()
assert 'replaying IU322InternalAD' in (rec/'stock.log').read_text()
with open(rec/'commands.tsv','w') as out:
 print('cwd','command','exit','combined_output',file=out,sep='\t')
 def command(label,cmd,wd='.'):
  print(wd,cmd,rc(label),label+'.log',sep='\t',file=out)
 for row in old:
  if row['origin']=='built':
   m=row['module']
   command(m,f'lean --trust=0 -j1 -DwarningAsError=true -R src -o build/{m}.olean src/{m}.lean')
 command('nominal','lean --trust=0 -j1 -DwarningAsError=true --stdin < receipts/nominal.stdin')
 for k in targets+['kernel','stock','internal-empty','axioms']:
  d,c,i,l=(rec/(k+'.command')).read_text().rstrip().split('\t')
  assert int(i)==0 and l==k+'.log'
  if k=='axioms':c+=' < receipts/inspect.stdin'
  command(k,c,d)
 command('export','leanexport IU322InternalAD -- '+' '.join((rec/'export-targets.txt').read_text().splitlines())+' > closure.jsonl')
 command('stock-empty','leanchecker --from-export closure.jsonl')
 command('export-names','python3 audit/export_names.py')
print(len(rows(rec/'commands.tsv')),'zero-exit compiler and kernel invocations')
print('Manifest SHA256',hashfile('imports.tsv'))
print('Passed exact signatures, freshness, independent replay, no project axioms, no hidden or missing input.')
