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
Path(path).write_text('''import IU11122RationalOpenTrace
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#print IU11122.openPad
#print IU11122.openPair
#print IU11122.OpenMark
#print IU11122.OpenCatalog
#print IU11122.OpenBook
#print IU11122.OpenTest
#print IU11122.OpenDecode
#print IU11122.EventList
#print IU11121.UnionSeq
#print IU11122.Rays
#print IU11122.SignedCut
#print IU11122.OpenRecipeRun
#print IU11122.OpenRecipeTrace
#check @IU11122.lessQ_iff
#check @IU11122.signed_old
#check @IU11122.signedQ_check
#check @IU11122.signedLT_check
#check @IU11122.signedCut_check
#check @IU11122.check_tag_one
#check @IU11122.old_omega
#check @IU11122.check_map
#check @IU11122.check_app
#check @IU11121.Extension.old_members
#check @IU11121.Extension.old_iff
#check @IU11121.Extension.old_ordered
#check @IU11122.decode_pair_iff
#check @IU11122.decode_pad_iff
#check @IU11122.open_book
#check @IU11122.make_event_list
#check @IU11121.ProductSpace.union_event
#check @IU11122.check_open_pad
#print axioms IU11122.check_open_pad
#check @IU11122.check_open_pair
#print axioms IU11122.check_open_pair
#check @IU11122.lessQ_check_iff
#print axioms IU11122.lessQ_check_iff
#check @IU11122.check_open_mark
#print axioms IU11122.check_open_mark
#check @IU11122.open_mark_from_ground
#print axioms IU11122.open_mark_from_ground
#check @IU11122.check_open_catalog
#print axioms IU11122.check_open_catalog
#check @IU11122.open_catalog_eq
#print axioms IU11122.open_catalog_eq
#check @IU11122.check_open_recipe
#print axioms IU11122.check_open_recipe
#check @IU11122.strict_open_upper_trace
#print axioms IU11122.strict_open_upper_trace
#check @IU11122.open_test_trace
#print axioms IU11122.open_test_trace
#check @IU11122.open_decode_trace
#print axioms IU11122.open_decode_trace
#check @IU11122.open_book_tag_trace
#print axioms IU11122.open_book_tag_trace
#check @IU11122.interpret_open_recipe
#print axioms IU11122.interpret_open_recipe
#check @IU11122.open_position_trace
#print axioms IU11122.open_position_trace
#check @IU11122.open_union_trace
#print axioms IU11122.open_union_trace
#check @IU11122.supplied_open_book_trace
#print axioms IU11122.supplied_open_book_trace
#check @IU11122.rational_open_trace
#print axioms IU11122.rational_open_trace

open IU16410 IU11121 IU11121.Forcing IU11121.Extension
section
variable {V : ZFCModel.{0}} {k j x b μ : V.obj}
  (fair : FairProduct V.toSets k j x b μ)
  (P : Presentation (randomOrder V.laws fair.2.2.2.1)) {G : Set V.obj}
  (gen : Generic (randomOrder V.laws fair.2.2.2.1) G)
#check @IU11122.rational_open_trace V
#check fun (S c K H p : V.obj) (S' c' : (extension P gen).obj) =>
  IU11122.rational_open_trace (S := S) (c := c) (K := K) (H := H) (p := p) P gen (S' := S') (c' := c')
end
''')
record('endpoint',['lean',*flags,'--stdin'],[path,'obj/'+modules[-1]+'.olean'],path)
