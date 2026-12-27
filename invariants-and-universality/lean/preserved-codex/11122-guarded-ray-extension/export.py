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
Path(path).write_text('''import IU11122GuardedRayExtension
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#print IU11122.SignedQ
#print IU11122.SignedCut
#print IU11122.Rays
#print IU11122.ZeroCut
#print IU11122.PoolCut
#print IU11122.GroundRayRecipes
#print IU11122.OpenBook
#print IU11122.RecipeSpace
#print IU11122.OpenRecipeRun
#print IU11122.RecipeEvaluator
#print IU11122.OpenRecipeTrace
#print IU11122.Observed
#print IU11121.Meas
#print IU11122.RayEventRow
#print IU11122.GuardRayValue
#print IU11122.RayTableDecoder
#print IU11122.CheckedRayTable
#print IU11122.GuardedRayExtension
#check @IU16410.ZFCModel.relate
#check @IU16410.ZFCModel.select
#check @IU11122.compose_internal
#check @IU11122.ray_meas
#check @IU11122.pull_observed
#check @IU11122.signed_borel
#check @IU11122.signed_enumeration
#check @IU11122.obs_some
#check @IU11122.obs_pool_round
#check @IU11122.obs_pool_down
#check @IU11122.pool_cut_iff
#check @IU11122.projection_zero
#check @IU11122.checked_zero_cut
#check @IU11122.signed_old
#check @IU11122.signedQ_check
#check @IU11122.signedCut_check
#check @IU11122.open_book
#check @IU11122.recipe_space
#check @IU11122.recipe_evaluator
#check @IU11122.check_open_recipe
#check @IU11122.supplied_open_book_trace
#check @IU11122.recipe_result_unique
#check @IU11122.check_map
#check @IU11122.check_app
#check @IU11121.Extension.old_members
#check @IU11121.Extension.old_iff
#check @IU11122.dRayEventRow
#print axioms IU11122.dRayEventRow
#check @IU11122.ray_event_row_exists
#print axioms IU11122.ray_event_row_exists
#check @IU11122.ray_event_row_iff
#print axioms IU11122.ray_event_row_iff
#check @IU11122.ray_event_row_graph
#print axioms IU11122.ray_event_row_graph
#check @IU11122.ray_event_row_meas
#print axioms IU11122.ray_event_row_meas
#check @IU11122.obs_signed_pool
#print axioms IU11122.obs_signed_pool
#check @IU11122.dGuardRayValue
#print axioms IU11122.dGuardRayValue
#check @IU11122.guard_ray_graph
#print axioms IU11122.guard_ray_graph
#check @IU11122.guard_ray_meas
#print axioms IU11122.guard_ray_meas
#check @IU11122.ray_table_decoder
#print axioms IU11122.ray_table_decoder
#check @IU11122.checked_signed_pool
#print axioms IU11122.checked_signed_pool
#check @IU11122.checked_ray_table
#print axioms IU11122.checked_ray_table
#check @IU11122.old_ray_row
#print axioms IU11122.old_ray_row
#check @IU11122.guarded_ray_extension
#print axioms IU11122.guarded_ray_extension
#check @IU11122.fair_guarded_ray_extension
#print axioms IU11122.fair_guarded_ray_extension
''')
record('endpoint',['lean',*flags,'--stdin'],[path,'obj/'+modules[-1]+'.olean'],path)
