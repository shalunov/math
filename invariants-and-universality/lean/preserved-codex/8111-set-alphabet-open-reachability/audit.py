from pathlib import Path as P
import re
order=['R8111'+x for x in 'Support Stages Ranks Stable Select Play Defense Stem Residual Result Audit'.split()]
P('order.txt').write_text(''.join(m+'\n' for m in order))
decl=[]
st=None
top='IU8111DC.TreeGame.'
reach=top+'Reachability.'
for m in order[:-1]:
 ns=top if m=='R8111Result' else reach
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
checks='''set_open_reachability relative_set_open_reachability residual_open_reachability
Challenge.Pruned.res Challenge.Pruned.path_iff Challenge.residual_move
Challenge.second_own Challenge.second_opponent Challenge.second_root'''.split()
checks+=['Reachability.'+k for k in '''table_exists TableAt.readback stage_eq zero_stage successor limit_stage recursion recurs_unique
rank_spec outside_rank rank_below bound_exists reached stabilizes attractor Stable.first Stable.first_cell Stable.hit
Stable.closed Stable.lower Stable.available move_spec Stable.strategy Stable.drop Stable.reaches Stable.inside
shelter_iff Stable.all_out Stable.some_out Stable.outside local_turn other_turn forced_prefix stem_mem
Defense.second residual_path residual_hit residual_avoid residual_outside'''.split()]
prints='''Tree OptionAt Turn Strategy Legal Follows Path Challenge.Pruned Challenge.Body Challenge.Second Challenge.OpponentAll'''.split()
prints+=['Reachability.'+k for k in '''child Force Cell Post Stage TableAt Recurs Won Earliest rank Bounds Stable Lower
Eligible Least move Descending Hits Reaches Safe shelter Defense firstSide goals'''.split()]
s='import R8111Result\n\n'+''.join('#check '+top+k+'\n' for k in checks)+'\n'+''.join('#print '+top+k+'\n' for k in prints)+'\n'+''.join('#print axioms '+k+'\n' for k,_,_ in decl)
P('src/R8111Audit.lean').write_text(s)
print('declarations',len(decl),'theorems',sum(k=='theorem' for _,_,k in decl))
