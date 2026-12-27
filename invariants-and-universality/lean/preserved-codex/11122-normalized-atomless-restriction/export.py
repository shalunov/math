from check import *
import re,csv
modules=Path('modules.txt').read_text().splitlines()
decs=[]
for n in modules:
 lines=Path('src/'+n+'.lean').read_text().splitlines()
 ns=''
 st=None
 for i,line in enumerate(lines,1):
  if line=='namespace Dyadic':ns='Dyadic.'
  if line=='end Dyadic':ns=''
  if not line:st=None
  m=re.match(r'^(def|theorem|structure) ([\w.]+)',line)
  if m:
   decs.append((n,i,m[1],'IU11122.'+ns+m[2]))
   if m[1]=='structure':
    st=m[2]
    decs.append((n,i,'constructor','IU11122.'+st+'.mk'))
  if st:
   proj=re.match(r'^  (\w+) : ',line)
   if proj:decs.append((n,i,'projection','IU11122.'+st+'.'+proj[1]))
path='receipt/axioms.stdin'
Path(path).write_text('import '+modules[-1]+'\n'+''.join('#print axioms '+d[-1]+'\n' for d in decs))
record('axioms',['lean',*flags,'--stdin'],[path,'obj/'+modules[-1]+'.olean'],path)
text=Path('receipt/axioms.receipt').read_text()
rows=[]
for n,i,k,d in decs:
 s=next(l for l in text.splitlines() if l.startswith("'"+d+"' "))
 ax=[] if 'does not depend on any axioms' in s else re.search(r'depends on axioms: \[(.*)\]',s)[1].split(', ')
 assert set(ax)<={'propext','Classical.choice','Quot.sound'}
 rows.append((n,i,k,d,','.join(ax) or '-'))
with open('receipt/exports.tsv','w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['module','line','kind','name','axioms']);w.writerows(rows)
from collections import Counter
print(Counter(r[2] for r in rows))
path='receipt/heads.stdin'
Path(path).write_text('import '+modules[-1]+'\nset_option pp.deepTerms true\nset_option pp.maxSteps 1000000\n'+''.join(('#check @' if k=='theorem' else '#print ')+d+'\n' for n,i,k,d,_ in rows if k in ['theorem','def','structure']))
record('heads',['lean',*flags,'--stdin'],[path,'obj/'+modules[-1]+'.olean'],path)

path='receipt/endpoint.stdin'
Path(path).write_text('''import IU11122NormalizedRestriction
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#print IU11122.SignedCut
#print IU11122.Rays
#print IU11121.Probability
#print IU11121.Atomless
#print IU11121.Cut
#print IU11121.Add
#print IU11121.UnitOne
#print IU11121.Forcing.Intersection
#print IU11122.ResidualLaw
#print IU11122.RatioProduct
#print IU11122.DivideTest
#print IU11122.CutDivision
#check @IU11122.countable_point_atoms
#check @IU11122.signed_singleton
#check @IU16410.ZFCModel.onto_of_small
#check @IU11122.countable_signed_event
#check @IU11122.point_atom_events
#check @IU11122.intersection_chain
#check @IU11122.residual_measure
#check @IU11122.division_frac
#check @IU11122.division_strict
#check @IU11122.division_empty_iff
#check @IU11122.division_cut
#check @IU11122.division_bracket
#check @IU11122.division_unit
#check @IU11122.division_add
#check @IU11122.division_continuous
#check @IU11122.restriction_quotient_graph
#check @IU11122.positive_restriction
#check @IU11122.atomless_restriction
#print axioms IU11122.residual_measure
#print axioms IU11122.division_unit
#print axioms IU11122.division_add
#print axioms IU11122.positive_restriction
#print axioms IU11122.atomless_restriction
''')
record('endpoint',['lean',*flags,'--stdin'],[path,'obj/'+modules[-1]+'.olean'],path)
