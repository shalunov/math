"""Deterministic module and term ancestry index for the received proof."""
from pathlib import Path
from hashlib import sha256, sha1
from collections import Counter
import re, sys, csv
def digest(f):
    return sha256(Path(f).read_bytes()).hexdigest()
def entries(f):
    return {p:h for h,p in (r.split("  ",1) for r in Path(f).read_text().splitlines())}
def checked(f):
    for p,h in entries(f).items():
        assert digest(p)==h,p
def read(name):
    return Path(name).read_text().splitlines()
def obj(m):
    return 'build/'+m.replace('.','/')+'.olean'
def module(f):
    return str(f)[:-5].replace('/','.')
def reach(g,roots):
    r=set()
    todo=list(roots)
    while todo:
        x=todo.pop()
        if x not in r:
            r.add(x)
            todo.extend(g[x]-r)
    return r
def closure(p):
    return reach(graph,[p])
def check_inputs():
    for f in ['pins/WalkSources.sha256','pins/ExtractionSources.sha256']:checked(f)
    assert digest('ProofInterface.lean')=='d3317e02a83538365cff201bff820b75f5caf59cec8ff262d56324d80c726707'
    assert len(first)==382 and len(overlay)==68 and not first & overlay
    assert set(local.values())-first-overlay=={'RR/ModelDegreeGraph.lean','RR/ModelA43.lean','RR/EditionXII.lean','ProofInterface.lean','InternalCheck.lean','PrintedCheck.lean'}
    assert len(stock)==193 and len(local)==456
    if '--inputs' in sys.argv:
        for m,p in stock.items():assert digest(p)==provider[m],p
    for m,p in local.items():
        data=Path(p).read_text()
        assert not re.search(r'(?m)^\s*(?:axiom|unsafe|opaque|partial|run_cmd|elab|macro)\s|\b(?:sorry|admit|native_decide|run_tac|implemented_by)\b', data),p
    assert reach(imports,['InternalCheck','PrintedCheck'])==local.keys()
    assert set(read('stock-used'))=={obj(m) for m in used} and len(used)==182
    assert set(read('stock-targets'))=={obj(m) for m in donors}
    print('456 project modules and the exact manifest for 182 used providers checked.')
stock={}
provider={}
for row in read('stock.tsv'):
    m,_,h=row.split('\t')
    stock[m]='stock/'+m.replace('.','/')+'.lean'
    provider[m]=h
local={module(p):str(p) for p in Path('RR').glob('*.lean')}
for m in ['GridBridge','LawProgramBridge','ProofInterface','BumpNames','InternalCheck','PrintedCheck']:
    local[m]=m+'.lean'
first=set(entries('pins/WalkSources.sha256'))
overlay=set(entries('pins/ExtractionSources.sha256'))
raw={m:re.findall(r'^import ([\w.]+)',Path(f).read_text(),re.M) for m,f in local.items()}
imports={m:set(r)&local.keys() for m,r in raw.items()}
donors={n for r in raw.values() for n in r if n in stock}
assert all(n in stock or n in local or n.startswith('Mathlib.') for r in raw.values() for n in r)
def mkname(f):return f[len('build/'):-len('.olean')].replace('/','.')
def stockdeps(s):
    f,d=s.split(':',1)
    return mkname(f),{mkname(v) for v in d.split()}
sd=dict(stockdeps(s) for s in read('Stock.mk') if s.startswith('build/'))
used=reach(sd,donors)
check_inputs()
if '--inputs' in sys.argv:raise SystemExit
out=Path(sys.argv[1]) if len(sys.argv)>1 else Path('evidence')
def write(file,cols,rows):
    with (out/file).open('w') as f:
        print(*cols,sep='\t',file=f)
        for row in rows:print(*row,sep='\t',file=f)
def kind(p):
    if p in first:return "walk"
    if p in overlay:return "extraction"
    if p=='ProofInterface.lean':return "interface"
    if p.endswith('Check.lean'):return "client"
    return "assembly"
write('modules.tsv',['module','file','layer','sha256','direct imports'],(
    [m,p,kind(p),digest(p),' '.join(raw[m])] for m,p in sorted(local.items())))
write('providers.tsv',['module','file','sha256','direct provider dependencies'],(
    [m,stock[m],provider[m],' '.join(sorted(sd[m]))] for m in sorted(used)))
rows=[r.split('\t') for r in read(out/'terms.tsv')[1:]]
graph={n:set(ds.split()) for m,n,k,ds in rows}
source={n:m for m,n,k,ds in rows}
theorems={n for m,n,k,ds in rows if k=='theorem'}
assert len(graph)==len(rows)==5704 and len(theorems)==4220
assert all(source[n] in local and graph[n] <= graph.keys() for n in graph)
axs=read(out/'Axioms.txt')
assert axs[-1]=='4230 theorem constants in 456 local modules'
seen={}
for s in axs[:-1]:
    m,n,a=s.split('\t')
    assert m in local and (not a or set(a.split(',')) <= {'propext','Classical.choice','Quot.sound'})
    assert seen.setdefault(n,a)==a
assert seen.keys()==theorems
print('Axiom audit',len(seen),'distinct theorem names,',dict(Counter(seen.values())))
targets=['RR.editionXII_with_Sacks','RR.editionXII_A43','RR.editionXII_graph','RR.Internal.ad','RR.Internal.ad_degree','RR.Internal.ad_via_law','RR.Internal.recovery','RR.Internal.extraction','RR.borel_degree','RR.borel','RR.fixed_index','RR.sacks','Printed.sacks_operator','Printed.sacks_program','RR.Internal.Cubical.positive_bump_names','RR.Internal.Assembly.tape_without_represented']
sets={t:closure(t) for t in targets}
for t in targets:assert seen[t]=='propext,Classical.choice,Quot.sound'
write('reach.tsv',['name','local declarations','theorems','modules'],(
   [t,len(s),len(s&theorems),len({source[n] for n in s})] for t,s in sets.items()))
write('use.tsv',['module']+targets,(
   [m]+[sum(source[n]==m for n in s) for s in sets.values()] for m in sorted(local)))
routes={
 'RR.Internal.ad':'RR.Internal.recovery RR.Internal.extraction RR.Internal.select_common RR.Internal.jump_on_cone RR.Internal.relative_complete RR.Internal.random_cone RR.Internal.cofinal_random',
 'RR.Internal.ad_degree':'RR.Internal.graph_iff RR.Internal.degree_graph_iff RR.Internal.ad',
 'RR.Internal.ad_via_law':'RR.Internal.Assembly.recover_run RR.Internal.Assembly.recovered_of_not_AD RR.Internal.Cubical.tape_choice RR.Internal.no_recovered_failure',
 'RR.Internal.recovery':'RR.Internal.Listing.Lottery.Shift.Energy.forward_marks RR.Internal.Listing.Lottery.Shift.Energy.joint_walk RR.Internal.Listing.Lottery.shared_law RR.Internal.shared_recovery',
 'RR.Internal.extraction':'RR.Internal.Cubical.grid_program RR.Internal.Cubical.law_coding RR.Internal.Cubical.cube_fixed_point RR.Internal.Cubical.random_tape RR.Internal.Energy.law_extraction RR.Internal.Cubical.recover_random',
 'RR.borel_degree':'RR.quotient_iff RR.borel RR.Slice.positive_recovery RR.Transport.shared_law RR.relative_complete RR.Slice.continuous_slice RR.Laws.law_coding RR.relative_random_extraction RR.random_cone',
 'RR.sacks':'RR.fixed_index RR.borel RR.W_borel',
 'Printed.sacks_program':'Printed.sacks_operator Printed.exact_sacks RR.sacks',
 'RR.editionXII_with_Sacks':'RR.Internal.ad RR.borel_degree RR.sacks'}
for t,rs in routes.items():
    assert set(rs.split())<=sets[t],(t,set(rs.split())-sets[t])
assert 'RR.Internal.extraction' not in sets['RR.Internal.recovery']
assert 'RR.Internal.recovery' not in sets['RR.Internal.extraction']
print('Checked principal proof paths and independent producer interfaces.')
