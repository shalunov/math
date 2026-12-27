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
Path(path).write_text('''import IU11122CountablePointAtoms
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#print IU11122.SignedCut
#print IU11122.Rays
#print IU11121.Probability
#print IU11121.ProductSpace.N
#print IU11121.ProductSpace.frac
#print IU16410.Sets.AtMost
#print IU11122.PointTierRow
#check @IU11122.signed_singleton
#check @IU11122.point_mass_set
#check @IU11122.point_atom_tier_bound
#check @IU16410.ZFCModel.cover_bound
#check @IU11122.dPointTierRow
#check @IU11122.point_tier_row_iff
#check @IU11122.point_tier_graph
#check @IU11122.nonempty_reciprocal_iff
#check @IU11122.point_tier_union
#check @IU11122.point_tier_union_iff
#check @IU11122.point_tier_relation
#check @IU11122.point_tier_countable
#check @IU11122.countable_point_atoms
#print axioms IU11122.point_tier_countable
#print axioms IU11122.countable_point_atoms
''')
record('endpoint',['lean',*flags,'--stdin'],[path,'obj/'+modules[-1]+'.olean'],path)
