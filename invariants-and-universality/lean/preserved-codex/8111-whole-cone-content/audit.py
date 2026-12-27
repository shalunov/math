from pathlib import Path as P
import re
order=[]
m='I8111Result'
while m.startswith('I8111'):
 assert m not in order
 order.append(m)
 m=re.search(r'^import (\w+)',P('src/'+m+'.lean').read_text(),re.M)[1]
assert m=='S8111Result' and len(order)==57
order=order[::-1]+['I8111Audit']
P('order.txt').write_text(''.join(m+'\n' for m in order))
decl=[]
st=None
top='IU8111DC.TreeGame.'
reach=top+'Challenge.Phase.'
for m in order[:-1]:
 ns=re.search(r'^namespace ([\w.]+)',P('src/'+m+'.lean').read_text(),re.M)[1]+'.'
 for line in P('src/'+m+'.lean').read_text().splitlines():
  a=re.match(r'^(def|theorem|structure) ([A-Za-z0-9_.]+)',line)
  if a:
   decl.append((ns+a[2],m,a[1]))
   st=ns+a[2] if a[1]=='structure' else None
  elif not line:st=None
  elif st and (f:=re.match(r'^  (\w+) : ',line)):
   decl.append((st+'.'+f[1],m,'projection'))
assert len(decl)==len(set(k for k,_,_ in decl))
P('declarations.tsv').write_text('declaration\tmodule\tkind\n'+''.join('\t'.join(d)+'\n' for d in decl))
checks=[top+k for k in '''Challenge.Fixed.read_prefix Challenge.Positive.region Challenge.Positive.safe_lift
Reachability.attractor Reachability.Stable.strategy Reachability.Stable.lower Reachability.Descending.at_turn
Challenge.Negative.first_iff Challenge.Negative.Origin.family Challenge.Negative.Located.stable
Challenge.Run.after Challenge.rule_plain Challenge.arena_snoc Challenge.second_opponent
Challenge.project_read select_spec'''.split()]
checks+='''IU8111DC.TreeGame.Challenge.finite_phase_switch IU8111DC.countable_projection
IU8111DC.escape_borel IU8111DC.to_borel IU8111DC.board_family_in_relative_model
IU8111DC.TreeGame.board_wins_iff IU8111.board_exists IU8111.board_decided
IU8111.global_cost IU8111.block_gives_cover IU8111.refute_escape IU8111.bank IU8111.reverse_step 
IU8111.upper_cut IU8111.lower_cut IU8111.cone_content_dc_of_decided
IU8111.cone_content_internal_ad IU8111.cone_content_internal_dc_upper IU8111.common_value
IU8111.content_iff IU8111.mass_iff IU8111.admissible_program IU8111.degree_invariance
IU8111.incidence_set IU8111.incidence_value IU8111.cone_content_graph_ad'''.split()
checks+=[k for k,m,d in decl if d=='theorem']
prints=[top+k for k in '''Challenge.Fixed.Shared Challenge.Fixed.Matched Challenge.Positive.Region Challenge.Positive.Clear
Challenge.Positive.Branch Challenge.Positive.Family Challenge.Positive.Lifted Challenge.Negative.Candidate
Challenge.Negative.Origin Challenge.Negative.Family Challenge.Negative.Lifted Challenge.missing
Challenge.Second Challenge.Below Reachability.Stable Reachability.Lower Strategy Obeys'''.split()]
prints+='''IU823FO.Model IU823FO.AD IU823FO.Wins IU8111.DC IU8111.BorelIncidence IU8111.Sections
IU8111.AtMostCountable IU8111.Member IU8111.IncidenceOf IU8111.HasCut IU8111.Delta IU8111.Content
IU8111.Less IU8111.Cap IU8111.OuterCap IU8111.Beyond IU8111.Covers IU8111.Enumerates IU8111.ComputableMass
IU8111.Decided IU8111.Chart.Borel IU8111.Chart.Sigma IU8111DC.Reads IU8111DC.TreeGame.Cover'''.split()
prints+=[k for k,m,d in decl if d in ['def','structure']]
s='import I8111Result\n\n'+''.join('#check '+k+'\n' for k in checks)+'\n'+''.join('#print '+k+'\n' for k in prints)+'\n'+''.join('#print axioms '+k+'\n' for k,_,_ in decl)
P('src/I8111Audit.lean').write_text(s)
print('declarations',len(decl),'theorems',sum(k=='theorem' for _,_,k in decl))
