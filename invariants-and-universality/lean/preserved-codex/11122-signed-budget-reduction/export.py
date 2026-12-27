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
Path(path).write_text('''import IU11122SignedBudgetReduction
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#print IU11122.SignedRayLaw
#print IU11122.SignedCut
#print IU11122.SignedQ
#print IU11122.SignedLT
#print IU11122.Rise
#print IU11122.Bridge
#print IU11122.LessQ
#print IU11122.OpenTest
#print IU11122.OpenCatalog
#print IU11122.OpenBook
#print IU11122.RawCharges
#print IU11122.OpenRecipeRun
#print IU11122.RecipeCovers
#print IU11122.Rays
#print IU11122.LineOpen
#print IU11122.Small
#print IU11122.NoNullHull
#print IU11122.Bank
#print IU11122.SectionFactor
#print IU11122.JointFullLocus
#print IU11121.FairProduct
#print IU11121.Probability
#print IU11121.Meas
#print IU11121.ProductSpace.Weight
#print IU11121.ProductSpace.Totals
#print IU11121.ProductSpace.Prefixes
#check @IU11122.signed_ray_probability
#check @IU11122.positive_cover_reduction
#check @IU11122.agreement_cover_reduction
#check @IU16410.ZFCModel.relate
#check @IU16410.ZFCModel.select
#check @IU11122.finite_budget
#check @IU11122.open_cover_reaches
#check @IU11122.ray_exact_weight
#print axioms IU11122.ray_exact_weight
#check @IU11122.signed_half_open_weight
#print axioms IU11122.signed_half_open_weight
#check @IU11122.signed_principal_null
#print axioms IU11122.signed_principal_null
#check @IU11122.signed_open_weight
#print axioms IU11122.signed_open_weight
#print IU11122.SpanBranch
#print axioms IU11122.SpanBranch
#print IU11122.Span
#print axioms IU11122.Span
#print IU11122.RawSpan
#print axioms IU11122.RawSpan
#check @IU11122.dRawSpan
#print axioms IU11122.dRawSpan
#check @IU11122.rawSpan_iff
#print axioms IU11122.rawSpan_iff
#check @IU11122.dSpan
#print axioms IU11122.dSpan
#check @IU11122.span_exists
#print axioms IU11122.span_exists
#check @IU11122.negative_numerator
#print axioms IU11122.negative_numerator
#check @IU11122.straight_span_bound
#print axioms IU11122.straight_span_bound
#check @IU11122.crossing_span_bound
#print axioms IU11122.crossing_span_bound
#check @IU11122.branch_charge
#print axioms IU11122.branch_charge
#check @IU11122.weight_cross_bound
#print axioms IU11122.weight_cross_bound
#check @IU11122.box_factor
#print axioms IU11122.box_factor
#check @IU11122.signed_box_bounds
#print axioms IU11122.signed_box_bounds
#print IU11122.OpenLength
#print axioms IU11122.OpenLength
#check @IU11122.dOpenLength
#print axioms IU11122.dOpenLength
#check @IU11122.open_length_cut
#print axioms IU11122.open_length_cut
#print IU11122.LengthGraph
#print axioms IU11122.LengthGraph
#check @IU11122.length_graph
#print axioms IU11122.length_graph
#check @IU11122.charge_le_length
#print axioms IU11122.charge_le_length
#check @IU11122.length_totals
#print axioms IU11122.length_totals
#check @IU11122.dLengthGraph
#print axioms IU11122.dLengthGraph
#print IU11122.IntervalHits
#print axioms IU11122.IntervalHits
#check @IU11122.dIntervalHits
#print axioms IU11122.dIntervalHits
#print IU11122.PrefixCeiling
#print axioms IU11122.PrefixCeiling
#check @IU11122.dPrefixCeiling
#print axioms IU11122.dPrefixCeiling
#print IU11122.LebesgueLengthNull
#print axioms IU11122.LebesgueLengthNull
#check @IU11122.dLebesgueLengthNull
#print axioms IU11122.dLebesgueLengthNull
#check @IU11122.raw_length_totals
#print axioms IU11122.raw_length_totals
#check @IU11122.interval_hits_cover
#print axioms IU11122.interval_hits_cover
#check @IU11122.totals_compare
#print axioms IU11122.totals_compare
#check @IU11122.measurable_length_enclosure
#print axioms IU11122.measurable_length_enclosure
#check @IU11122.small_length_enclosures
#print axioms IU11122.small_length_enclosures
#check @IU11122.reciprocal_enclosures
#print axioms IU11122.reciprocal_enclosures
#check @IU11122.length_null_hull
#print axioms IU11122.length_null_hull
#check @IU11122.length_positive_of_no_null_hull
#print axioms IU11122.length_positive_of_no_null_hull
#print IU11122.OpenOnLine
#print axioms IU11122.OpenOnLine
#check @IU11122.dOpenOnLine
#print axioms IU11122.dOpenOnLine
#check @IU11122.signed_above_code
#print axioms IU11122.signed_above_code
#check @IU11122.ordered_window
#print axioms IU11122.ordered_window
#check @IU11122.upper_test_exists
#print axioms IU11122.upper_test_exists
#check @IU11122.open_line_space
#print axioms IU11122.open_line_space
#check @IU11122.open_line_empty
#print axioms IU11122.open_line_empty
#check @IU11122.open_line_pair
#print axioms IU11122.open_line_pair
#check @IU11122.open_line_seq
#print axioms IU11122.open_line_seq
#check @IU11122.open_line_cap
#print axioms IU11122.open_line_cap
#print IU11122.Sandwich
#print axioms IU11122.Sandwich
#print IU11122.LineRegular
#print axioms IU11122.LineRegular
#print IU11122.GuardedSmall
#print axioms IU11122.GuardedSmall
#check @IU11122.dGuardedSmall
#print axioms IU11122.dGuardedSmall
#check @IU11122.guarded_small_iff
#print axioms IU11122.guarded_small_iff
#print IU11122.RawRegular
#print axioms IU11122.RawRegular
#check @IU11122.dRawRegular
#print axioms IU11122.dRawRegular
#check @IU11122.raw_regular_iff
#print axioms IU11122.raw_regular_iff
#check @IU11122.regular_class
#print axioms IU11122.regular_class
#check @IU11122.regular_complement
#print axioms IU11122.regular_complement
#check @IU11122.regular_cup
#print axioms IU11122.regular_cup
#check @IU11122.empty_measurable_line
#print axioms IU11122.empty_measurable_line
#check @IU11122.empty_line_small
#print axioms IU11122.empty_line_small
#print IU11122.OpenBudgetRow
#print axioms IU11122.OpenBudgetRow
#check @IU11122.dOpenBudgetRow
#print axioms IU11122.dOpenBudgetRow
#check @IU11122.open_budget_rows
#print axioms IU11122.open_budget_rows
#check @IU11122.read_open_budget
#print axioms IU11122.read_open_budget
#check @IU11122.budgeted_event_union
#print axioms IU11122.budgeted_event_union
#check @IU11122.outer_regular_union
#print axioms IU11122.outer_regular_union
#check @IU11122.regular_empty
#print axioms IU11122.regular_empty
#check @IU11122.regular_prefixes
#print axioms IU11122.regular_prefixes
#check @IU11122.regular_countable_cup
#print axioms IU11122.regular_countable_cup
#check @IU11122.regular_sigma
#print axioms IU11122.regular_sigma
#check @IU11122.strict_upper_event
#print axioms IU11122.strict_upper_event
#check @IU11122.small_right_interval
#print axioms IU11122.small_right_interval
#check @IU11122.regular_signed_ray
#print axioms IU11122.regular_signed_ray
#check @IU11122.signed_line_regularity
#print axioms IU11122.signed_line_regularity
#check @IU11122.closed_open_enclosure
#print axioms IU11122.closed_open_enclosure
#check @IU11122.null_open_enclosure
#print axioms IU11122.null_open_enclosure
#check @IU11122.signed_length_open_sandwich
#print axioms IU11122.signed_length_open_sandwich
#print IU11122.RayOff
#print axioms IU11122.RayOff
#check @IU11122.dRayOff
#print axioms IU11122.dRayOff
#check @IU11122.one_ray_lusin
#print axioms IU11122.one_ray_lusin
#print IU11122.LusinRow
#print axioms IU11122.LusinRow
#check @IU11122.dLusinRow
#print axioms IU11122.dLusinRow
#check @IU11122.lusin_roster
#print axioms IU11122.lusin_roster
#check @IU11122.lusin_exception
#print axioms IU11122.lusin_exception
#print IU11122.LineContinuousOn
#print axioms IU11122.LineContinuousOn
#check @IU11122.continuous_off_rays
#print axioms IU11122.continuous_off_rays
#check @IU11122.signed_closed_lusin
#print axioms IU11122.signed_closed_lusin
#check @IU11122.lusin_positive_piece
#print axioms IU11122.lusin_positive_piece
#check @IU11122.signed_tail_mass
#print axioms IU11122.signed_tail_mass
#check @IU11122.tail_small
#print axioms IU11122.tail_small
#print IU11122.SignedBox
#print axioms IU11122.SignedBox
#check @IU11122.open_tails
#print axioms IU11122.open_tails
#check @IU11122.bounded_closed_lusin
#print axioms IU11122.bounded_closed_lusin
#check @IU11122.positive_hull_threshold
#print axioms IU11122.positive_hull_threshold
#check @IU11122.signed_bounded_lusin
#print axioms IU11122.signed_bounded_lusin
#check @IU11122.open_realization
#print axioms IU11122.open_realization
#check @IU11122.union_ceiling_iff
#print axioms IU11122.union_ceiling_iff
#print IU11122.ChargedRecipes
#print axioms IU11122.ChargedRecipes
#check @IU11122.null_charged_recipes
#print axioms IU11122.null_charged_recipes
#check @IU11122.charged_recipes_hull
#print axioms IU11122.charged_recipes_hull
#print IU11122.ArrayBudget
#print axioms IU11122.ArrayBudget
#check @IU11122.named_prefix_budget
#print axioms IU11122.named_prefix_budget
#check @IU11122.charged_iff_null
#print axioms IU11122.charged_iff_null
#print IU11122.NamedBudgetObstruction
#print axioms IU11122.NamedBudgetObstruction
#check @IU11122.checked_line_subset
#print axioms IU11122.checked_line_subset
#check @IU11122.obstruction_iff_null_hull
#print axioms IU11122.obstruction_iff_null_hull
#check @IU11122.signed_budget_reduction
#print axioms IU11122.signed_budget_reduction
''')
record('endpoint',['lean',*flags,'--stdin'],[path,'obj/'+modules[-1]+'.olean'],path)
