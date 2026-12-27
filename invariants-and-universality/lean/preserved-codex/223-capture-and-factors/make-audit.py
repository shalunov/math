from pathlib import Path as P
import re
def build(name,head,modules,deps,terms):
 a=['import '+head,'set_option pp.universes true']
 names=[]
 for m in modules:
  stack=[]
  for l in P('src/'+m+'.lean').read_text().splitlines():
   if l.startswith('namespace '):stack.append(l.split()[1])
   elif l.startswith('end '):stack.pop()
   v=re.match(r'^(def|theorem|structure) (\S+)',l)
   if v:
    n='.'.join(stack+[v.group(2)])
    names.append((m,n))
    a.extend(['#check @'+n,'#print axioms '+n])
    if v.group(1)!='theorem':a.append('#print '+n)
  assert not stack
 for n in deps:a.extend(['#check @'+n,'#print axioms '+n])
 for n in terms:a.append('#print '+n)
 P('src/'+name+'.lean').write_text('\n'.join(a)+'\n')
 P(name+'-declarations.tsv').write_text('module\tdeclaration\n'+''.join(f'{m}\t{n}\n' for m,n in names))
 print(name,len(names))
o=P('order.txt').read_text().split()
d=['IU222FO.'+n for n in 'Dyadic.sample_null Dyadic.inner sections_of_ad zero_one_of_ad fair_facts_of_ad'.split()]+['IU821FO.positive_piece','IU221FO.cheap_chain','IU221FO.fixed_filler']
t=['IU222FO.'+n for n in 'Null Cover Typical Positive Sections CountableIn FlipPair RealList OnList Captured CaptureFor'.split()]+['IU823FO.AD']
build('S223CaptureAudit','S223Capture',o[1:6],d,t)
d+=['IU223FO.Path.internal_from_readers','IU223FO.Path.internal_from_inputs','IU223FO.Path.independent_samples','IU223FO.common_lower_of_readers','IU221FO.fair_head','IU821FO.printed_local_selection_821','IU222FO.support_of_inputs']
t+=['IU223FO.'+n for n in 'ZeroOne Path.SectionSource Path.SampleSource Path.Conclusion Path.IndependentSamples Family Pattern Intrinsic Pairs Common C Lower Pairwise Samples JointLaw JointWith Raw Lift Matches Supports Reads EssentialAt'.split()]+['IU222FO.'+n for n in 'unary DegreeSet FiniteSlices FiniteIn Cone X'.split()]+['IU823FO.Machine.Evaluates','IU821FO.Borel','IU821FO.Small']
build('S223Audit','S223Result',o,d,t)
