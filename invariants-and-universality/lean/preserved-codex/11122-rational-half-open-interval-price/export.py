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
Path(path).write_text('''import IU11122RationalIntervalPrice
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#print IU11122.BinaryPushforward
#print IU11122.RationalOpenPrices
#print IU11122.UnitSegment
#print IU11122.OpenBook
#print IU11122.OpenTest
#print IU11122.OpenCover
#print IU11121.ProductSpace.Totals
#print IU11122.PriceTest
#print IU11122.OpenPrice
#print IU11121.ProductSpace.Weight
#check @IU11122.single_open_cover
#check @IU11122.interval_slack
#check @IU11122.interval_in_unit_segment
#check @IU11122.interior_open_bound
#check @IU11122.top_open_charge
#check @IU11122.interval_price_test
#check @IU11122.rational_interval_pullback
#check @IU11122.probability_le_open_cover_cost
#check @IU11122.open_cover_cost_le_rational_interval
#check @IU11122.rational_interval_price
#print axioms IU11122.open_cover_cost_le_rational_interval
#print axioms IU11122.rational_interval_price
''')
record('endpoint',['lean',*flags,'--stdin'],[path,'obj/'+modules[-1]+'.olean'],path)
