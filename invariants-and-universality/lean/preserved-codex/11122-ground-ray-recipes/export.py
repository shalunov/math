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
Path(path).write_text('''import IU11122GroundRayRecipes
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#print IU11122.SignedQ
#print IU11122.SignedCut
#print IU11122.LessQ
#print IU11122.Rays
#print IU11122.OpenTest
#print IU11122.openPair
#print IU11122.openPad
#print IU11122.OpenMark
#print IU11122.OpenCatalog
#print IU11122.OpenBook
#print IU11122.OpenDecode
#print IU11122.Enumerated
#print IU11122.RecipeSpace
#print IU11122.EventList
#print IU11121.UnionSeq
#print IU11122.OpenRecipeRun
#print IU11122.RecipeEvaluator
#print IU11121.Meas
#print IU11122.CatalogEntry
#print IU11122.LocalRayBasis
#print IU11122.RaySafe
#print IU11122.RayChoice
#print IU11122.RecipeAt
#print IU11122.GroundRayRecipes
#check @IU11122.signed_enumeration
#check @IU11122.pair_count
#check @IU16410.ZFCModel.onto_of_small
#check @IU16410.ZFCModel.map_space
#check @IU16410.ZFCModel.relate
#check @IU16410.ZFCModel.select
#check @IU11122.compose_internal
#check @IU11122.dLessQ
#check @IU11122.dOpenTest
#check @IU11122.open_book
#check @IU11122.recipe_space
#check @IU11122.recipe_evaluator
#check @IU11122.meas_signed
#check @IU11122.dCatalogEntry
#print axioms IU11122.dCatalogEntry
#check @IU11122.open_catalog_enumeration
#print axioms IU11122.open_catalog_enumeration
#check @IU11122.dRaySafe
#print axioms IU11122.dRaySafe
#check @IU11122.safe_pair_iff
#print axioms IU11122.safe_pair_iff
#check @IU11122.pad_ne_open_pair
#print axioms IU11122.pad_ne_open_pair
#check @IU11122.dRayChoice
#print axioms IU11122.dRayChoice
#check @IU11122.ray_choice_pair
#print axioms IU11122.ray_choice_pair
#check @IU11122.ray_choice_unique
#print axioms IU11122.ray_choice_unique
#check @IU11122.ray_choice_pad
#print axioms IU11122.ray_choice_pad
#check @IU11122.dRecipeAt
#print axioms IU11122.dRecipeAt
#check @IU11122.single_ray_recipe
#print axioms IU11122.single_ray_recipe
#check @IU11122.ray_recipe_roster
#print axioms IU11122.ray_recipe_roster
#check @IU11122.recipe_at_choice
#print axioms IU11122.recipe_at_choice
#check @IU11122.ray_recipe_exact
#print axioms IU11122.ray_recipe_exact
#check @IU11122.ground_ray_recipes
#print axioms IU11122.ground_ray_recipes
''')
record('endpoint',['lean',*flags,'--stdin'],[path,'obj/'+modules[-1]+'.olean'],path)
