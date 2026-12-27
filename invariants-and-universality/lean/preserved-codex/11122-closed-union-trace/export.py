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
Path(path).write_text('''import IU11122ClosedUnionTrace
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#print IU11122.RecipeSpace
#print IU11122.RawEventList
#print IU11121.ProductSpace.CodedUnion
#print IU11122.EventList
#print IU11121.UnionSeq
#print IU11121.Diff
#print IU11122.OpenBook
#print IU11122.OpenRecipeRun
#print IU11122.OpenRecipeTrace
#print IU11122.RawRecipeValue
#print IU11122.RecipeEvaluator
#print IU11122.RationalLayers
#print IU11122.RecipeRosterCheck
#print IU11122.RationalLayerTrace
#check @IU16410.ZFCModel.map_space
#check @IU16410.ZFCModel.map_ext
#check @IU16410.ZFCModel.relate
#check @IU16410.ZFCModel.select
#check @IU11122.compose_internal
#check @IU11122.signedCut_check
#check @IU11122.old_omega
#check @IU11122.check_map
#check @IU11122.check_app
#check @IU11121.Extension.old_members
#check @IU11121.Extension.old_iff
#check @IU11122.dRawEventList
#check @IU11122.rawEventList_iff
#check @IU11121.ProductSpace.union_iff
#check @IU11121.ProductSpace.union_event
#check @IU11122.interpret_open_recipe
#check @IU11122.check_open_recipe
#check @IU11122.supplied_open_book_trace
#check @IU11122.open_book
#check @IU11122.recipe_space
#print axioms IU11122.recipe_space
#check @IU11122.dRawRecipeValue
#print axioms IU11122.dRawRecipeValue
#check @IU11122.recipe_value_iff
#print axioms IU11122.recipe_value_iff
#check @IU11122.recipe_result_unique
#print axioms IU11122.recipe_result_unique
#check @IU11122.recipe_evaluator
#print axioms IU11122.recipe_evaluator
#check @IU11122.recipe_evaluator_unique
#print axioms IU11122.recipe_evaluator_unique
#check @IU11122.event_complement_map
#print axioms IU11122.event_complement_map
#check @IU11122.rational_layers
#print axioms IU11122.rational_layers
#check @IU11122.layers_repeat
#print axioms IU11122.layers_repeat
#check @IU11122.layers_pad
#print axioms IU11122.layers_pad
#check @IU11122.layers_all_full
#print axioms IU11122.layers_all_full
#check @IU11122.check_recipe_roster
#print axioms IU11122.check_recipe_roster
#check @IU11122.aligned_recipe_trace
#print axioms IU11122.aligned_recipe_trace
#check @IU11122.rational_layer_trace_with_books
#print axioms IU11122.rational_layer_trace_with_books
#check @IU11122.rational_layer_trace
#print axioms IU11122.rational_layer_trace
#check @IU11122.repeated_layer_trace
#print axioms IU11122.repeated_layer_trace
#check @IU11122.padded_layer_trace
#print axioms IU11122.padded_layer_trace
#check @IU11122.closed_union_trace
#print axioms IU11122.closed_union_trace

open IU16410 IU11121 IU11121.Forcing IU11121.Extension
section
variable {V : ZFCModel.{0}} {k j x b μ : V.obj}
  (fair : FairProduct V.toSets k j x b μ)
  (P : Presentation (randomOrder V.laws fair.2.2.2.1)) {G : Set V.obj}
  (gen : Generic (randomOrder V.laws fair.2.2.2.1) G)
#check fun (S c K H R Q : V.obj) (S' c' : (extension P gen).obj) =>
  IU11122.rational_layer_trace (S := S) (c := c) (K := K) (H := H) (R := R) (Q := Q) P gen (S' := S') (c' := c')
#check fun (S c K H Y Q : V.obj) (S' c' : (extension P gen).obj) =>
  IU11122.closed_union_trace (S := S) (c := c) (K := K) (H := H) (Y := Y) (Q := Q) P gen (S' := S') (c' := c')
end
''')
record('endpoint',['lean',*flags,'--stdin'],[path,'obj/'+modules[-1]+'.olean'],path)
