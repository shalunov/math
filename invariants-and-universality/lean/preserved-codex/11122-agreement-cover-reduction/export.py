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
Path(path).write_text('''import IU11122AgreementCoverReduction
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#print IU11121.Meas
#print IU11121.Product
#print IU11121.Generated
#print IU11121.Probability
#print IU11121.Stronger
#print IU11121.Positive
#print IU11121.FairProduct
#print IU11122.SignedQ
#print IU11122.SignedCut
#print IU11122.Rays
#print IU11122.Bridge
#print IU11122.Rise
#print IU11122.ZeroCut
#print IU11122.Normalized
#print IU11122.GraphBelow
#print IU11122.RealReadout
#print IU11122.NamedBits
#print IU11122.JointReader
#print IU11122.JointOpen
#print IU11122.BorelProduct
#print IU11122.SymbolChart
#print IU11122.PairReader
#print IU11122.GroundRayRecipes
#print IU11122.RealDecoder
#print IU11122.GuardedRayExtension
#print IU11122.UniversallyNullOn
#print IU11122.NoNullHull
#print IU11122.Bank
#print IU11122.OpenBook
#print IU11122.OpenRecipeRun
#print IU11122.RecipeSpace
#print IU11122.OpenCatalog
#print IU11122.BinaryPushforward
#check @IU16410.ZFCModel.relate
#check @IU16410.ZFCModel.select
#check @IU11121.Extension.as_name
#check @IU11121.Extension.satisfaction
#check @IU11121.Extension.randomOver
#check @IU11121.Extension.old_members
#check @IU11121.ProductSpace.sequence_readout
#check @IU11122.real_graph_reader
#check @IU11122.retained_position_lookup
#check @IU11122.ground_index_roster
#check @IU11122.zero_symbol_projections
#check @IU11122.ground_ray_recipes
#check @IU11122.guarded_ray_extension
#check @IU11122.signedCut_check
#check @IU11122.read_bank
#check @IU11122.union_truth
#check @IU11122.push_probability
#check @IU11122.rational_closed_lower
#check @IU11122.open_book_tag_trace
#check @IU11122.measurable_prefixes
#check @IU11122.null_patch_union
#print IU11122.DigitHit
#print axioms IU11122.DigitHit
#print IU11122.SoleDigit
#print axioms IU11122.SoleDigit
#print IU11122.TotalDigit
#print axioms IU11122.TotalDigit
#check @IU11122.dDigitHit
#print axioms IU11122.dDigitHit
#check @IU11122.dSoleDigit
#print axioms IU11122.dSoleDigit
#check @IU11122.dTotalDigit
#print axioms IU11122.dTotalDigit
#check @IU11122.digit_hit_iff
#print axioms IU11122.digit_hit_iff
#check @IU11122.obs_total_digit
#print axioms IU11122.obs_total_digit
#check @IU11122.total_digit_unique
#print axioms IU11122.total_digit_unique
#print IU11122.BaireRule
#print axioms IU11122.BaireRule
#check @IU11122.dBaireRule
#print axioms IU11122.dBaireRule
#check @IU11122.baire_rule_exists
#print axioms IU11122.baire_rule_exists
#print IU11122.BaireCodes
#print axioms IU11122.BaireCodes
#check @IU11122.total_baire_codes
#print axioms IU11122.total_baire_codes
#print IU11122.WordHit
#print axioms IU11122.WordHit
#print IU11122.WordValue
#print axioms IU11122.WordValue
#check @IU11122.dWordValue
#print axioms IU11122.dWordValue
#check @IU11122.word_hit_iff
#print axioms IU11122.word_hit_iff
#check @IU11122.word_bit_graph
#print axioms IU11122.word_bit_graph
#check @IU11122.two_value_ext
#print axioms IU11122.two_value_ext
#print IU11122.ProjectedWords
#print axioms IU11122.ProjectedWords
#check @IU11122.projected_words
#print axioms IU11122.projected_words
#print IU11122.Window
#print axioms IU11122.Window
#print IU11122.SafeWindow
#print axioms IU11122.SafeWindow
#check @IU11122.window_iff
#print axioms IU11122.window_iff
#check @IU11122.obs_window
#print axioms IU11122.obs_window
#check @IU11122.finite_window
#print axioms IU11122.finite_window
#check @IU11122.obs_window_union
#print axioms IU11122.obs_window_union
#check @IU11122.joint_obs
#print axioms IU11122.joint_obs
#check @IU11122.joint_input_graph
#print axioms IU11122.joint_input_graph
#check @IU11122.chain_meas
#print axioms IU11122.chain_meas
#check @IU11122.rays_unique
#print axioms IU11122.rays_unique
#print IU11122.ChartFeed
#print axioms IU11122.ChartFeed
#check @IU11122.chart_feed
#print axioms IU11122.chart_feed
#check @IU11122.retained_stream
#print axioms IU11122.retained_stream
#check @IU11122.named_feed_at
#print axioms IU11122.named_feed_at
#check @IU11122.named_borel_feed
#print axioms IU11122.named_borel_feed
#print IU11122.LineOpen
#print axioms IU11122.LineOpen
#print IU11122.LineContinuous
#print axioms IU11122.LineContinuous
#print IU11122.AgreementFor
#print axioms IU11122.AgreementFor
#check @IU11122.line_local_basis
#print axioms IU11122.line_local_basis
#check @IU11122.ground_retention
#print axioms IU11122.ground_retention
#print IU11122.OldPairFormula
#print axioms IU11122.OldPairFormula
#check @IU11122.old_pair_holds
#print axioms IU11122.old_pair_holds
#check @IU11122.subgraph_app
#print axioms IU11122.subgraph_app
#print IU11122.FullGraphBelow
#print axioms IU11122.FullGraphBelow
#check @IU11122.old_domain_name
#print axioms IU11122.old_domain_name
#print IU11122.SwitchEntry
#print axioms IU11122.SwitchEntry
#check @IU11122.switch_name
#print axioms IU11122.switch_name
#check @IU11122.switch_name_read
#print axioms IU11122.switch_name_read
#print IU11122.PatchedOldName
#print axioms IU11122.PatchedOldName
#check @IU11122.patched_old_name
#print axioms IU11122.patched_old_name
#print IU11122.BorelOnOld
#print axioms IU11122.BorelOnOld
#check @IU11122.agreement_readback
#print axioms IU11122.agreement_readback
#print IU11122.PositivePart
#print axioms IU11122.PositivePart
#check @IU11122.positive_part
#print axioms IU11122.positive_part
#check @IU11122.positive_above_zero
#print axioms IU11122.positive_above_zero
#check @IU11122.interior_normalized
#print axioms IU11122.interior_normalized
#check @IU11122.binary_interior
#print axioms IU11122.binary_interior
#check @IU11122.exceptional_paths
#print axioms IU11122.exceptional_paths
#print IU11122.QuantileAt
#print axioms IU11122.QuantileAt
#check @IU11122.dQuantileAt
#print axioms IU11122.dQuantileAt
#check @IU11122.quantile_graph
#print axioms IU11122.quantile_graph
#print IU11122.SignedQuantile
#print axioms IU11122.SignedQuantile
#check @IU11122.signed_quantile
#print axioms IU11122.signed_quantile
#check @IU11122.measure_le_off_patch
#print axioms IU11122.measure_le_off_patch
#check @IU11122.signed_cdf_at
#print axioms IU11122.signed_cdf_at
#print IU11122.SignedRayLaw
#print axioms IU11122.SignedRayLaw
#check @IU11122.signed_ray_probability
#print axioms IU11122.signed_ray_probability
#print IU11122.TotalGraphFormula
#print axioms IU11122.TotalGraphFormula
#check @IU11122.raw_graph_iff
#print axioms IU11122.raw_graph_iff
#check @IU11122.total_graph_holds
#print axioms IU11122.total_graph_holds
#print IU11122.SignedOrderTable
#print axioms IU11122.SignedOrderTable
#check @IU11122.signed_order_table
#print axioms IU11122.signed_order_table
#print IU11122.LineCutFormula
#print axioms IU11122.LineCutFormula
#check @IU11122.line_cut_holds
#print axioms IU11122.line_cut_holds
#print IU11122.FullLineFormula
#print axioms IU11122.FullLineFormula
#check @IU11122.full_line_holds
#print axioms IU11122.full_line_holds
#check @IU11122.checked_signed_order
#print axioms IU11122.checked_signed_order
#check @IU11122.total_name_iff
#print axioms IU11122.total_name_iff
#check @IU11122.full_graph_condition
#print axioms IU11122.full_graph_condition
#check @IU11122.extension_borel_agreement
#print axioms IU11122.extension_borel_agreement
#check @IU11122.ground_family_condition
#print axioms IU11122.ground_family_condition
#print IU11122.RecipeQueries
#print axioms IU11122.RecipeQueries
#check @IU11122.recipe_queries
#print axioms IU11122.recipe_queries
#print IU11122.QueryAt
#print axioms IU11122.QueryAt
#check @IU11122.RecipeQueries.entry
#print axioms IU11122.RecipeQueries.entry
#check @IU11122.RecipeQueries.hits
#print axioms IU11122.RecipeQueries.hits
#check @IU11122.RecipeQueries.unique
#print axioms IU11122.RecipeQueries.unique
#print IU11122.ActiveTag
#print axioms IU11122.ActiveTag
#check @IU11122.dActiveTag
#print axioms IU11122.dActiveTag
#print IU11122.SectionTest
#print axioms IU11122.SectionTest
#check @IU11122.dSectionTest
#print axioms IU11122.dSectionTest
#check @IU11122.section_test_iff
#print axioms IU11122.section_test_iff
#check @IU11122.active_roster
#print axioms IU11122.active_roster
#check @IU11122.active_union
#print axioms IU11122.active_union
#print IU11122.SectionTable
#print axioms IU11122.SectionTable
#check @IU11122.section_table
#print axioms IU11122.section_table
#check @IU11122.recipe_entries
#print axioms IU11122.recipe_entries
#check @IU11122.active_truth
#print axioms IU11122.active_truth
#check @IU11122.query_truth
#print axioms IU11122.query_truth
#check @IU11122.section_truth
#print axioms IU11122.section_truth
#check @IU11122.prepend_event
#print axioms IU11122.prepend_event
#check @IU11122.shifted_roster
#print axioms IU11122.shifted_roster
#check @IU11122.section_preimage
#print axioms IU11122.section_preimage
#check @IU11122.stronger_on_factor
#print axioms IU11122.stronger_on_factor
#print IU11122.SectionFactor
#print axioms IU11122.SectionFactor
#check @IU11122.positive_section_factor
#print axioms IU11122.positive_section_factor
#print IU11122.WindowCharge
#print axioms IU11122.WindowCharge
#print IU11122.WindowActive
#print axioms IU11122.WindowActive
#print IU11122.WindowHit
#print axioms IU11122.WindowHit
#check @IU11122.dWindowActive
#print axioms IU11122.dWindowActive
#check @IU11122.dWindowCharge
#print axioms IU11122.dWindowCharge
#check @IU11122.dWindowHit
#print axioms IU11122.dWindowHit
#check @IU11122.section_window_iff
#print axioms IU11122.section_window_iff
#check @IU11122.full_section_iff
#print axioms IU11122.full_section_iff
#check @IU11122.obs_active_tag
#print axioms IU11122.obs_active_tag
#check @IU11122.obs_active_window
#print axioms IU11122.obs_active_window
#check @IU11122.obs_window_hit
#print axioms IU11122.obs_window_hit
#print IU11122.AllCharges
#print axioms IU11122.AllCharges
#check @IU11122.dAllCharges
#print axioms IU11122.dAllCharges
#check @IU11122.obs_all_charges
#print axioms IU11122.obs_all_charges
#check @IU11122.full_parameter_locus
#print axioms IU11122.full_parameter_locus
#print IU11122.RecipeCovers
#print axioms IU11122.RecipeCovers
#check @IU11122.all_sections_below
#print axioms IU11122.all_sections_below
#check @IU11122.named_cover_bank
#print axioms IU11122.named_cover_bank
#check @IU11122.named_open_hull
#print axioms IU11122.named_open_hull
#check @IU11122.rectangle_sigma
#print axioms IU11122.rectangle_sigma
#print IU11122.QueryRectangle
#print axioms IU11122.QueryRectangle
#check @IU11122.query_rectangle_obs
#print axioms IU11122.query_rectangle_obs
#check @IU11122.joint_section_event
#print axioms IU11122.joint_section_event
#check @IU11122.joint_section_graph
#print axioms IU11122.joint_section_graph
#print IU11122.BothSections
#print axioms IU11122.BothSections
#check @IU11122.rectangle_probes
#print axioms IU11122.rectangle_probes
#check @IU11122.both_sections
#print axioms IU11122.both_sections
#check @IU11122.section_maps
#print axioms IU11122.section_maps
#check @IU11122.all_levels_full
#print axioms IU11122.all_levels_full
#print IU11122.JointFullLocus
#print axioms IU11122.JointFullLocus
#check @IU11122.joint_full_locus
#print axioms IU11122.joint_full_locus
#print IU11122.CoverReduction
#print axioms IU11122.CoverReduction
#check @IU11122.positive_cover_reduction
#print axioms IU11122.positive_cover_reduction
#check @IU11122.agreement_cover_reduction
#print axioms IU11122.agreement_cover_reduction
''')
record('endpoint',['lean',*flags,'--stdin'],[path,'obj/'+modules[-1]+'.olean'],path)
