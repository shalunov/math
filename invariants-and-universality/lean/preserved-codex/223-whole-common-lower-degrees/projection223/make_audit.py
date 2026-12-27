import re
from pathlib import Path as P
order=P('order.txt').read_text().split()
def audit(client,ms,deps,show):
 lines=['import '+ms[-1],'set_option pp.universes true','set_option pp.proofs false']
 rows=['module\tdeclaration\trole']
 for m in ms:
  for kind,n in re.findall(r'^(def|theorem) (\S+)',P('src',m+'.lean').read_text(),re.M):
   n='IU223FO.Project.'+n
   lines+=['#check @'+n,'#print axioms '+n]
   rows.append(m+'\t'+n+'\t'+kind)
   if kind=='def':lines.append('#print '+n)
 for n in deps:
  lines+=['#check @'+n,'#print axioms '+n]
  rows.append('retained\t'+n+'\tdependency')
 for n in show:lines.append('#print '+n)
 P('src',client+'.lean').write_text('\n'.join(lines)+'\n')
 P(client+'-declarations.tsv').write_text('\n'.join(rows)+'\n')
 print(client,len(rows)-1-len(deps),len(deps))
d=['IU222FO.sections_of_ad','IU222FO.Dyadic.sample_null','IU222FO.zero_one_of_ad','IU222FO.fair_facts_of_ad','IU221FO.sample_at']
t=['IU823FO.AD','IU222FO.CountableIn','IU222FO.Typical','IU222FO.Positive','IU222FO.Sections','IU222FO.Dyadic.Vanishes','IU221FO.Numbered','IU221FO.stripe']
audit('P223ProjectionAudit',order[:1],d,t)
d+=['IU223FO.'+n for n in 'Lists.capture_of_ad Slice.least_factors Slice.common_lower_alternative Slice.internal_with_slices Slice.obstruction_with_size Slice.localize Slice.combine Path.internal_from_readers Path.internal_from_inputs Path.independent_samples Path.raw_exists finite_switch lower_list cone_all common_tests pair_substitute'.split()]
t+=['IU222FO.'+n for n in 'Cone FiniteSlices Exact X changed OneOutput Head CaptureFor'.split()]
t+=['IU223FO.'+n for n in 'Slice.ObstructedOne Slice.Obstruction Slice.GoodAt Slice.AE Slice.record Slice.Factors Slice.Factor Slice.Least Family EssentialAt Supports Reads Overlap Common C Lower Known May PairLaw PairWith Pairwise Samples Path.Conclusion Path.IndependentSamples Pattern Intrinsic Pairs law Path.rawLaw Lift Matches JointLaw JointWith'.split()]
audit('P223Audit',order,d,t)
