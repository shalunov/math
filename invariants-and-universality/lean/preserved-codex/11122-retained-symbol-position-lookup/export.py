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
Path(path).write_text('''import IU11122RetainedPositionLookup
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#print IU11121.FairProduct
#print IU11122.ArrayRead
#print IU11122.NamedBits
#print IU11121.Forcing.BitEvent
#print IU11122.Symbols
#print IU11122.IndexRestriction
#print IU11122.RetainedRosters
#print IU11122.Rays
#print IU11122.SignedRay
#print IU11122.RetainedBit
#print IU11122.RetainedWord
#print IU11122.RetainedBitMap
#print IU11122.NamedSymbolStrings
#check @IU16410.ZFCModel.cut
#check @IU16410.ZFCModel.relate
#check @IU16410.ZFCModel.select
#check @IU11122.checked_index_data
#check @IU11122.check_product
#check @IU11122.old_omega
#check @IU11121.Extension.old_succ
#check @IU11122.signedCut_check
#check @IU11122.checked_zero_cut
#check @IU11122.countable_signed_event
#check @IU11122.signed_borel
#check @IU11122.ray_meas
#check @IU11122.retained_word_unique
#check @IU11122.retained_word
#check @IU11122.retained_word_graph
#check @IU11122.retained_address
#check @IU11122.retained_bit_iff
#check @IU11122.retained_bit_event
#check @IU11122.retained_bit_map
#check @IU11122.named_symbol_strings
#check @IU11122.retained_symbol_lookup
#check @IU11122.retained_position_lookup
#print axioms IU11122.retained_word_unique
#print axioms IU11122.retained_word
#print axioms IU11122.retained_word_graph
#print axioms IU11122.retained_address
#print axioms IU11122.retained_bit_iff
#print axioms IU11122.retained_bit_event
#print axioms IU11122.retained_bit_map
#print axioms IU11122.named_symbol_strings
#print axioms IU11122.retained_symbol_lookup
#print axioms IU11122.retained_position_lookup
''')
record('endpoint',['lean',*flags,'--stdin'],[path,'obj/'+modules[-1]+'.olean'],path)
