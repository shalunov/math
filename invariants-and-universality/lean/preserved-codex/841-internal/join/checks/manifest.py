"""Verify the original sources and pinned imports read-only. Emit the new delta manifest on stdout."""
import json,re,hashlib,collections
from pathlib import Path
root=Path(__file__).resolve().parents[2]
join=root/'join'
def read(f): return (root/f).read_text()
def record(f):
 f=(root/f).relative_to(root)
 b=(root/f).read_bytes()
 return {'path':str(f),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
         'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def mod(f,od):
 r=record(f)
 r.update(module=f.stem,imports=re.findall(r'^import\s+(\S+)',read(f),re.M),
          object=record(od/(f.stem+'.olean')))
 return r
old=json.loads(read('audit/manifest.json'))
for group in ('stock','source_delta','checks','logs'):
 for r in old[group]:
  c=record(r['path'])
  for key in c:
   if key in r: assert r[key]==c[key],(r['path'],key)
revision='28ac933f555c53418085573cb69302ed132ea0ac'
tree=json.loads(read('join/stock/tree.json'))
assert tree['sha']==revision and not tree['truncated']
paths={f['path']:f['sha'] for f in tree['tree'] if f['type']=='blob'}
prefix='invariants-and-universality/lean/preserved-codex/'
orders=[]
donor=[]
for target,folder,orderfile in [('IURawComparisons842','842-internal','checks/order.tsv'),('IU822FairExistence','822','source-order.tsv')]:
 order=join/'stock'/folder/orderfile
 pin=record(order)
 pin['upstream']=prefix+folder+'/'+orderfile
 assert pin['git_blob']==paths[pin['upstream']]
 orders.append(pin)
 rows=[l.split('\t') for l in read(order).splitlines()]
 names=read(join/'stock'/(target+'.deps')).splitlines()
 ids=[r[0] for r in rows]
 assert [folder+'/'+n for n in ids if folder+'/'+n in names]==names
 for ref in names:
  f=join/'stock'/(ref+'.lean')
  r=mod(f,join/'build')
  r['upstream']=prefix+ref+'.lean'
  assert r['git_blob']==paths[r['upstream']]
  row=rows[ids.index(f.stem)]
  assert r['sha256']==row[1 if folder=='842-internal' else 3],f
  if folder=='822': assert row[2]==r['git_blob'] and row[1]==r['upstream']
  donor.append(r)
assert len(donor)==172
for r in donor+orders: r['revision']=revision
rev844='dcebfadeed6f365d2c01e790c29d612450e6b3ff'
folder844=join/'stock'/'844-internal'
up844=prefix+'844-internal/'
idx844=json.loads(read(folder844/'files.json'))
o=record(folder844/'imports.tsv')
assert o['git_blob']==idx844['imports.tsv']
o.update(upstream=up844+'imports.tsv',revision=rev844)
orders.append(o)
rows844=[l.split('\t') for l in read(folder844/'imports.tsv').splitlines()]
assert len(rows844)==217
assert [(r['module'],r['sha256']) for r in donor[:91]]==[(n,h) for n,h,*_ in rows844[:91]]
assert read(join/'stock'/'IU844PosPart.deps').splitlines()==['844-internal/src/'+r[0] for r in rows844[91:]]
for n,h,*imps in rows844[91:]:
 rel='src/'+n+'.lean'
 r=mod(folder844/rel,join/'build')
 assert r['git_blob']==idx844[rel] and r['sha256']==h,n
 r.update(upstream=up844+rel,revision=rev844)
 donor.append(r)
assert len(donor)==298
imports844={r['module']:r['imports'] for r in donor}
assert all(imports844[name]==imps.split() for name,sha,imps in rows844)
original=[mod(root/r['path'],root/'audit'/'strict') for r in old['source_delta']]
new=[mod(join/'work'/(name+'.lean'),join/'strict') for name in read('join/checks/order.txt').splitlines()]
order=original+donor+new
mods={}
stock=set()
for m in order:
 assert m['module'] not in mods
 for imp in m['imports']:
  if imp.startswith('Mathlib.'): stock.add(imp)
  else: assert imp in mods,(m,imp)
 mods[m['module']]=m
def closure(roots):
 names=set(roots)
 done=set()
 while names-done:
  m=(names-done).pop()
  done.add(m)
  names.update(i for i in mods[m]['imports'] if i in mods)
 return done
roots=['IU841Boundary','IU841MissingMass']
terminal=closure(['IU841MissingMass'])
receipt_only=[m['module'] for m in order if m['module'] not in terminal]
assert closure(roots)==set(mods),set(mods)-closure(roots)
assert len(original)==12
assert {p.stem for p in (join/'work').glob('*.lean')}==set(m['module'] for m in new)
strict=read('join/logs/strict.log')
assert strict.count('exit 0')==len(new)
flags='--trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true'
for m in new:
 name=m['module']
 cmd=f"lean {flags} -o ../strict/{name}.olean {name}.lean\nexit 0\n{m['sha256']}  {name}.lean\n{m['object']['sha256']}  ../strict/{name}.olean"
 assert strict.count(cmd)==1,name
 assert not re.search(r'\b(sorry|admit|axiom|unsafe|partial)\b',read(m['path'])),name
 m['lines']=len(read(m['path']).splitlines())
 m['theorems']=[(n if n=='IU841_internal_missing_mass' else 'IU841.Link.'+n) for n in re.findall(r'^theorem ([^\s(]+)',read(m['path']),re.M)]
receipts=['strict','named','named-more','imported','imported-more','all-axioms']
extra=[('-next',['IU841Boundary','IU841RowInterval']),('-order',['IU841Boundary','IU841Ordered']),('-tape',['IU841Boundary','IU841CommonTest']),
 ('-add',['IU841Boundary','IU841IntegralAdd']),('-joint',['IU841Boundary','IU841JointLaw']),
 ('-exchange',['IU841Boundary','IU841SquareExchange']),('-docks',['IU841Boundary','IU841Positive844']),
 ('-final',['IU841MissingMass'])]
receipts += [k+t for k in ('named','imported') for t,_ in extra]
logs={f:read('join/logs/'+f+'.log') for f in receipts}
for k,v in logs.items():
 assert old['toolchain'] in v and 'error:' not in v and 'warning:' not in v
 if k!='strict': assert v.endswith('exit 0\n')
allproofs=set(n for m in new for n in m['theorems'])
allowed={'propext','Classical.choice.{u}','Quot.sound.{u}'}
def axioms(log):
 result={}
 for n,s in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]",log,re.M):
  assert set(s.split(', '))<=allowed,(n,s)
  result[n]=s
 return result
checks=axioms(logs['all-axioms'])
for tag,_ in extra:
 checks.update(axioms(logs['imported'+tag]))
assert set(checks)==allproofs and len(checks)==sum(len(m['theorems']) for m in new)
groups=[]
base=['IU841Selection','IURawComparisons842','IU822FairExistence']
for suffix,target in [('', ['IU841Choice','IU841ZeroColumn']),('-more',['IU841ChangeTape'])]+extra:
 if suffix=='-docks': base=base+['IU844PosPart']
 if suffix=='-final': base=['IU841Positive844']
 raw=logs['named'+suffix]
 count=int(re.search('only (\\d+) new declarations',raw)[1])
 names=re.findall('^Stock kernel accepted exact imported type and proof (.*)$',raw,re.M)
 assert set(names)==set(axioms(logs['imported'+suffix]))
 assert all(n in allproofs for n in names)
 if suffix=='-final':
  assert 'IU841_internal_missing_mass' in names
  t=logs['imported-final'].split('@IU841_internal_missing_mass.')[1]
  assert '⋯' not in t and '…' not in t and 'result L T D Z η' in t
  assert checks['IU841_internal_missing_mass']=='propext, Classical.choice.{u}, Quot.sound.{u}'
 else: assert 'IU841_internal_missing_mass absent' in raw
 delta=closure(target)-closure(base)
 groups.append({'base':base,'imports':target,'modules':len(delta),'new_constants':count,'exact_kernel_type_value':names,'log':'join/logs/named'+suffix+'.log'})
 base=target
assert sum(g['modules'] for g in groups)==len(new)
assert 'Data.Protected.mk' in logs['imported-more']
counterexamples=['IU841.Link.constBoundary', 'IU841.Link.squareBoundary']
highlights=['comparison','compactAvoidance','fair','chooseCodes','ordered','sections','tapeAnalysis','rowInterval','colInterval','constProb','commonTest','attainedQuota','integralAdd','integralLimit','jointLaw','squareExchange','sublawExchange',
 'ad844','dyadic844','test844','rawZero844','positivePart','protectedInputs','identifyRestriction','sharpTV','restrictionExtrema','missingMass']
named={n for g in groups for n in g['exact_kernel_type_value']}
assert all('IU841.Link.'+n in named for n in highlights)
assert all(n in named for n in counterexamples)
assert all(closure(g['base'])<=closure(g['imports']) for g in groups)

dock=read('join/work/IU841Membership.lean').split('def PositivePart')[1].split('end IU841.Link')[0].strip()
assert ''.join(read(m['path']) for m in new).count('theorem IU841_internal_missing_mass')==1
manifest={
 'status':'Complete. IU841_internal_missing_mass under the literal internal hypotheses, with named proof and imported full type.',
 'paths':'Relative to the native iu841 workspace. This manifest lives at join/manifest.json.',
 'target':'IU841_internal_missing_mass','label':'cmp:thm:missingmass','manuscript':old['manuscript'],'source_blob':old['source_blob'],
 'statement_context':[337,384],'proof_context':[557,625],'statement':[354,374],'proof':[584,622],
 'declaration':{'path':'join/work/IU841MissingMass.lean','lines':[13,180],'compiler':['join/logs/strict.log',464,467],
                'kernel':['join/logs/named-final.log',1,12],'fresh_import_type':['join/logs/imported-final.log',69,238],
                'axioms':['join/logs/imported-final.log',239,240]},
 'toolchain':old['toolchain'],'mathlib':old['mathlib'],
 'direct_mathlib':[record('mathlib/'+n.replace('.','/')+'.lean') for n in sorted(stock)],
 'compiler_flags':flags.split(),'original_manifest':record('audit/manifest.json'),
 'original_source':original,'original_audit':old['checks']+old['logs'],
 'public_anchors':['shalunov/math@'+revision,'shalunov/math@'+rev844],'public_orders':orders,'public_sources':donor,
 'input_theorems':['IU842.printed_internal_raw_comparisons_8_4_2','IU822Internal.zf_ad_fairCoin_exists','IU844.printed_internal_positive_part_8_4_4'],
 'new_source':new,'new_module_count':len(new),'new_bytes':sum(m['bytes'] for m in new),
 'source_order':'Each of original_source, public_sources and new_source is ordered. The first two are disjoint dependencies. The package includes original_source and new_source, with audit_only modules separated from the terminal closure. Public sources are pinned by revision, path, Git blob and SHA-256. Object hashes are local evidence only. Named kernel checks excluded existing imports from each delta.',
 'root_imports':roots,'terminal_root':'IU841MissingMass','audit_only':receipt_only,'terminal_closure':len(terminal),'receipt_groups':groups,
 'axiom_sets':dict(collections.Counter(checks.values())),
 'named_proofs':len(named),'new_declarations':sum(g['new_constants'] for g in groups),
 'terminal_new_source_bytes':sum(m['bytes'] for m in new if m['module'] in terminal),
 'checks':[record(f) for f in sorted((join/'checks').glob('*')) if f.is_file()],
 'receipts':[record('join/logs/'+name+'.log') for name in receipts],
 'public_order_inputs':[record('join/stock/'+name+'.deps') for name in ['IURawComparisons842','IU822FairExistence','IU844PosPart']],
 'positive_part':'def PositivePart '+dock,
 'checked_highlights':['IU841.Link.'+n for n in highlights]+['IU841_internal_missing_mass'],
 'receiver_obstructions':counterexamples, 
 'scope':'The largest represented sublaw is the restriction off the common D. Compact quota, represented-prior distance, iterated discrepancy and test score attain their extrema. The same L, T, D and Borel null Z work for the prior and every absolutely continuous internal prior.',
 'open_inputs':[],
 'integration_check':'Data.lower truncates the integrand at one. constBoundary and squareBoundary show why the unrestricted Integration and SquareAnalysis fields of the historical conditional Data.remaining cannot be supplied. constProb and squareExchange cover the actual mass-at-most-one applications. The terminal theorem adds no hypothesis and keeps all finite represented laws.',
 'verifier_note':'The completed named stock-kernel checks excluded existing imports. An earlier attempted leanchecker --help was stopped after it appeared to begin default checking. Its targets are unknown. No evidence from it is used.'
}
print(json.dumps(manifest,ensure_ascii=False,indent=2))
