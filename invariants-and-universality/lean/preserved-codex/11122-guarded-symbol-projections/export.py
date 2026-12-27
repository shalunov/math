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
Path(path).write_text('''import IU11122SymbolProjections
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#print IU11122.SignedQ
#print IU11122.SignedCut
#print IU11122.ZeroCut
#print IU11122.Rays
#print IU11121.Meas
#print IU11122.Slots
#print IU11122.Address
#print IU11122.addr
#print IU11122.RealChart
#print IU11122.PairReader
#print IU11122.CodeFor
#print IU11122.Observed
#print IU11122.SymbolRow
#print IU11122.RowFormula
#print IU11122.PoolCut
#print IU11122.GoodSymbol
#print IU11122.SymbolOutputRule
#print IU11122.ProjectionFormula
#print IU11122.SymbolValues
#check @IU16410.ZFCModel.relate
#check @IU16410.ZFCModel.select
#check @IU16410.ZFCModel.map_space
#check @IU11122.obs_some
#check @IU11122.obs_all
#check @IU11122.real_coordinates
#check @IU11122.chart_readback
#check @IU11122.symbol_row_exists
#check @IU11122.symbol_row_readback
#check @IU11122.obs_signed_guard
#check @IU11122.raw_symbol_graph
#check @IU11122.obs_good_symbol
#check @IU11122.symbol_output_meas
#check @IU11122.projection_roster
#check @IU11122.symbol_projection_readback
#check @IU11122.symbol_projections
#check @IU11122.projection_zero
#check @IU11122.zero_symbol_projections
#check @IU11122.projection_on_code
#check @IU11122.symbol_chart_projections
#print axioms IU11122.obs_signed_guard
#print axioms IU11122.projection_roster
#print axioms IU11122.symbol_projection_readback
#print axioms IU11122.symbol_projections
#print axioms IU11122.zero_symbol_projections
#print axioms IU11122.symbol_chart_projections
''')
record('endpoint',['lean',*flags,'--stdin'],[path,'obj/'+modules[-1]+'.olean'],path)
