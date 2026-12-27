import re
from pathlib import Path as P
order=[]
def visit(n):
 if n in order or not n.startswith("F223"): return
 for d in re.findall('^import (\\w+)',P("src",n+".lean").read_text(),re.M): visit(d)
 order.append(n)
visit("F223Terminal")
initial=order.copy()
visit("F223Final")
def keep(path,data):
 if path.exists():assert path.read_text()==data
 else:path.write_text(data)
assert set(order)=={p.stem for p in P("src").glob("F223*.lean") if 'Audit' not in p.stem}
P('order.txt').write_text('\n'.join(order)+'\n')
def audit(client,ms,deps,show):
 lines=['import '+ms[-1],'set_option pp.universes true','set_option pp.proofs false']
 rows=['module\tdeclaration\trole']
 for m in ms:
  for kind,n in re.findall(r'^(def|theorem) (\S+)',P('src',m+'.lean').read_text(),re.M):
   n='IU223FO.Fixed.'+n
   lines+=['#check @'+n,'#print axioms '+n]
   rows.append(m+'\t'+n+'\t'+kind)
   if kind=='def':lines.append('#print '+n)
 for n in deps:
  lines+=['#check @'+n,'#print axioms '+n]
  rows.append('retained\t'+n+'\tdependency')
 for n in show:lines.append('#print '+n)
 keep(P('src',client+'.lean'),'\n'.join(lines)+'\n')
 keep(P(client+'-declarations.tsv'),'\n'.join(rows)+'\n')
 print(client,len(ms),len(rows)-1-len(deps),len(deps))
d=['IU222FO.Decode.'+k for k in 'two_root_tables support_or_residue unbounded_gain coded_core dispatch_exact ticket_injective shrink_to_empty'.split()]
d+=['IU222FO.sections_of_ad','IU222FO.zero_one_of_ad','IU222FO.fair_facts_of_ad','IU223FO.Lists.capture_of_ad','IU225.FiniteCert.checks_prefix','IU222FO.CertifiedRecoding.tLe_iff_certificates']
t=['IU823FO.AD','IU823FO.TLe','IU222FO.Decode.Eventual','IU222FO.Decode.Revealed','IU222FO.Decode.Verified','IU222FO.CertifiedRecoding.Recognizes','IU223FO.Slice.Obstruction','IU223FO.Slice.AE','IU222FO.Dyadic.Vanishes','IU222FO.FiniteSlices']
audit('F223DecoderAudit',order[:order.index('F223Cuts')+1],d,t)
subs=order[:order.index('F223Cuts')+1]+order[len(initial):order.index('F223Unlisted')+1]
audit('F223PublicAudit',subs,d,t)
d+=['IU223FO.Project.'+n for n in 'independent_stripes two_independent_reals anchor anchored_site residual fixed_test whole_from_finite_slices common_lower_progress'.split()]
d+=['IU223FO.Path.internal_from_readers','IU223FO.Path.internal_from_inputs','IU223FO.Path.independent_samples','IU223FO.common_lower_of_readers','IU223FO.common_tests','IU223FO.Slice.common_lower_alternative']
t+=['IU223FO.Project.'+n for n in 'isMap DiffuseLaw value charged Whole Anchored Residual'.split()]
t+=['IU223FO.'+n for n in 'Family Supports C Common Overlap Pattern Intrinsic Pairs Pairwise Samples Path.Conclusion Path.IndependentSamples law Path.rawLaw'.split()]
audit('F223Audit',initial,d,t)

d+=['IU223FO.Project.'+n for n in 'diffuse_rebased shifted_recovers absent_site diffuse_site insert_isMap'.split()]
d+=['IU223FO.Slice.join_law','IU223FO.Slice.combine','IU223FO.lower_list']
t+=['IU223FO.Reads','IU222FO.Cone','IU223FO.PairLaw','IU223FO.Lift','IU223FO.Slice.ObstructedOne','IU222FO.CountableIn']
audit('F223FinalAudit',order,d,t)
