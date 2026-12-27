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
Path(path).write_text('''import IU11122GroundIndexRoster
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#print IU11122.Symbols
#print IU11122.SymbolChart
#print IU11122.CodeMap
#print IU11122.Roster
#print IU11122.RowsAt
#print IU11122.NoNullHull
#print IU11122.IndexRestriction
#print IU11122.StoredIndices
#print IU11122.RestrictedRow
#print IU11122.IndexTargets
#print IU11122.ReadList
#print IU11122.RetainedRosters
#check @IU16410.ZFCModel.relate
#check @IU16410.ZFCModel.select
#check @IU16410.ZFCModel.map_space
#check @IU16410.ZFCModel.inverse
#check @IU11122.original_roster
#check @IU11122.ground_symbol_thinning
#check @IU11122.restrict_symbol_indices
#check @IU11122.empty_index_restriction
#check @IU11122.stored_indices
#check @IU11122.stored_indices_empty
#check @IU11122.restrict_stored_indices
#check @IU11122.retained_rosters
#check @IU11122.checked_index_data
#check @IU11122.checked_retained_sets
#check @IU11122.ground_index_roster
#print axioms IU11122.restrict_symbol_indices
#print axioms IU11122.restrict_stored_indices
#print axioms IU11122.retained_rosters
#print axioms IU11122.checked_index_data
#print axioms IU11122.checked_retained_sets
#print axioms IU11122.ground_index_roster
''')
record('endpoint',['lean',*flags,'--stdin'],[path,'obj/'+modules[-1]+'.olean'],path)
