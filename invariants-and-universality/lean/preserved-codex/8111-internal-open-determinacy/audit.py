from pathlib import Path as P
import re
order=["O8111Open","O8111History","O8111Arena","O8111Recursion","O8111Stages","O8111Rank","O8111Bound","O8111Strategies","O8111Play","O8111Determined","O8111Client","O8111Audit"]
P('order.txt').write_text(''.join(m+'\n' for m in order))
decl=[]
st=None
for m in order[:-1]:
 ns='IU8111DC.'
 for line in P('src/'+m+'.lean').read_text().splitlines():
  if line=='namespace Reach':ns='IU8111DC.Reach.'
  if line=='end Reach':ns='IU8111DC.'
  a=re.match('^(def|theorem|structure) ([A-Za-z0-9_.]+)',line)
  if a:
   decl.append((ns+a[2],m,a[1]))
   st=ns+a[2] if a[1]=='structure' else None
  elif not line:st=None
  elif st and (f:=re.match('^  (\\w+) : ',line)):
   decl.append((st+'.'+f[1],m,'projection'))
assert len(decl)==len(set(k for k,_,_ in decl))
P('declarations.tsv').write_text('declaration\tmodule\tkind\n'+''.join('\t'.join(d)+'\n' for d in decl))
checks=['IU8111DC.'+k for k in ['open_board_determined','isOpen_board_determined','open_hit_iff','relative_open_family','relative_open_boards','transfer_open','Reach.positions','Reach.all_moves','Reach.left_iff','Reach.right_iff','Reach.play_first','Reach.play_second','Reach.recursion','Reach.recurs_unique','Reach.zero_stage','Reach.successor','Reach.limit_stage','Reach.rank_spec','Reach.rank_graph','Reach.bound_exists','Reach.stable','Reach.attractor','Reach.force_lower','Reach.opener_least','Reach.opener_default','Reach.blocker_least','Reach.blocker_default','Reach.opener_in','Reach.blocker_in','Reach.no_descent','Reach.eventually_hit','Reach.never_hit','Reach.open_wins','Reach.avoid_wins']]
prints=['IU8111DC.OpenHit']+['IU8111DC.Reach.'+k for k in ['key','left','right','advance','Valid','Hit','Force','Post','Stage','Recurs','Earliest','rank','Drop','Stay','opener','blocker']]
s='import O8111Client\n\n'+''.join('#check '+k+'\n' for k in checks)+'\n'+''.join('#print '+k+'\n' for k in prints)+'\n'+''.join('#print axioms '+k+'\n' for k,_,_ in decl)
P('src/O8111Audit.lean').write_text(s)
