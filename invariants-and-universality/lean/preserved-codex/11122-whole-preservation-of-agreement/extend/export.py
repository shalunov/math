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
Path(path).write_text('import '+modules[-1]+'\nset_option pp.deepTerms true\nset_option pp.maxSteps 1000000\n'+
    ''.join('#print '+n+'\n' for n in '''IU11122.SignedRayLaw IU11122.SignedCut IU11122.OpenTest IU11122.OpenCatalog IU11122.RawCharges IU11122.Rays IU11122.NoNullHull IU11122.LebesgueLengthNull IU11122.OpenLength IU11122.PrefixCeiling IU11122.IntervalHits IU11122.LengthGraph IU11122.AgreementFor IU11122.LineContinuous IU11122.LengthAgreement IU11122.JointFullLocus IU11122.SectionFactor IU11122.BorelOnOld IU11122.FullGraphBelow IU11122.UniversallyNullOn IU11122.SignedQ IU11122.SignedLT IU11122.Span IU11122.LineOpen IU11122.LineContinuousOn IU11122.SignedRay IU11121.Generated IU11121.Sigma IU11121.Probability IU11121.Atomless IU11121.FairProduct IU11121.Positive IU11121.Extension.Presentation IU11121.Forcing.Generic IU11121.RandomOver'''.split())+
    ''.join('#check @'+n+'\n#print axioms '+n+'\n' for n in '''IU16410.ZFCModel.relate IU16410.ZFCModel.select IU11122.signed_box_bounds IU11122.signed_principal_null IU11122.null_open_enclosure IU11122.length_null_hull IU11122.signed_length_null_iff IU11122.length_agreement_iff IU11122.agreement_readback IU11122.signed_bounded_lusin IU11122.named_cover_bank IU11122.union_truth IU11122.uniform_named_sections IU11122.safe_section IU11122.length_name_readback IU11122.section_barrier IU11122.length_outer_preservation IU11122.closed_length_agreement IU11122.full_graph_condition IU11122.signed_ray_probability IU11121.Extension.random_code IU11121.Extension.in_filter IU11121.ProductSpace.fair_product IU11121.Extension.extension_spec'''.split())+
    ''.join(('#check @' if k=='theorem' else '#print ')+d+'\n#print axioms '+d+'\n' for n,i,k,d,_ in rows if k in ['theorem','def','structure']))
record('endpoint',['lean',*flags,'--stdin'],[path,'obj/'+modules[-1]+'.olean'],path)
