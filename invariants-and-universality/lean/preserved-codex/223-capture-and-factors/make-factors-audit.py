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
build('S223FactorsAudit','S223Factors',P('factors-order.txt').read_text().split(),['IU223FO.Slice.common_lower_alternative','IU223FO.Lists.capture_of_ad','IU223FO.Slice.internal_with_slices','IU223FO.Slice.canonical_slice_or_obstruction','IU223FO.Slice.from_readers'],['IU223FO.Path.Conclusion','IU223FO.Path.IndependentSamples','IU223FO.EssentialAt','IU223FO.Slice.Least','IU223FO.Slice.Factor','IU223FO.Slice.ObstructedOne','IU223FO.Slice.Obstruction','IU222FO.FiniteSlices','IU222FO.CaptureFor'])
