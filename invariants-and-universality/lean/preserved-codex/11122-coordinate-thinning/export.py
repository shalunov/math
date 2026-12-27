from check import *
import re,csv
modules=Path('modules.txt').read_text().splitlines()
decs=[]
for n in modules:
 lines=Path('src/'+n+'.lean').read_text().splitlines()
 ns=''
 st=None
 for i,line in enumerate(lines,1):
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
Path(path).write_text('''import IU11122CoordinateThinning
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#print IU11122.SignedCut
#print IU11122.Rays
#print IU11121.Sigma
#print IU11121.Probability
#print IU11121.Atomless
#print IU11121.Cut
#print IU11121.LT
#print IU11121.Meas
#print IU11121.Pre
#print IU11121.UnionSeq
#print IU11122.PushLaw
#print IU11122.UniversallyNullOn
#print IU11122.ReciprocalCover
#print IU11122.FiberAtoms
#print IU11122.PatchFormula
#print IU11122.PatchPair
#print IU11122.SymbolPatch
#check @IU16410.ZFCModel.relate
#check @IU16410.ZFCModel.select
#check @IU16410.ZFCModel.cover_bound
#check @IU11122.atomless_restriction
#check @IU11122.push_probability
#check @IU11122.reciprocal_covers
#check @IU11122.cover_intersection
#check @IU11122.universal_null_hull
#check @IU11122.off_atom_hull
#check @IU11122.fiber_atoms_iff
#check @IU11122.patch_formula_iff
#check @IU11122.symbol_patch_roster
#check @IU11122.null_patch_prefixes
#check @IU11122.null_patch_union
#check @IU11122.symbol_atom_union
#check @IU11122.coordinate_thinning
#print axioms IU11122.universal_null_hull
#print axioms IU11122.off_atom_hull
#print axioms IU11122.symbol_patch_roster
#print axioms IU11122.null_patch_union
#print axioms IU11122.symbol_atom_union
#print axioms IU11122.coordinate_thinning
''')
record('endpoint',['lean',*flags,'--stdin'],[path,'obj/'+modules[-1]+'.olean'],path)
