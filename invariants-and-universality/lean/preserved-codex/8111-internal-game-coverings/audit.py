from pathlib import Path as P
import re
order=['G8111'+x for x in 'Graphs Trees Strategies Levels Compose Projection Cover Ordinary Keys Bridge Runs Outcome Choice Laws Language Bank Restriction Client Audit'.split()]
P('order.txt').write_text(''.join(m+'\n' for m in order))
decl=[]
st=None
ns='IU8111DC.TreeGame.'
for m in order[:-1]:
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
checks='''board_wins_iff covered_board_wins covered_strategy relative_cover_transfer
covers_iff cover_codes_unique identity Cover.comp Cover.lift Cover.legal Cover.finite
Cover.comp_forward Cover.comp_send Cover.left_unit Cover.right_unit Cover.assoc
Projection.at_cut Projection.graph Projection.comp_path Levels.whole_graph Levels.recover
Levels.causal Levels.readback Levels.comp_whole identity_whole
matched_complement matched_comp preimage_matched descend descend_preimage
paths_iff stock_iff finite_node Maps.split Maps.drop_snoc compatible_iff follows_iff
restrictions assemble extend_relative strategy_alphabet relative_strategies relative_path
transcript_unique transcript outcome_play outcome_unique winner_exclusive
ordinary_open weave_path weave_separate separate_weave segment_mem segment_read
segment_surj address_inj encode_spec decode_spec encode_decode decode_unused
Represents.follow Represents.winning board_at validD'''.split()
prints='''Exact Maps Tree Path Turn Legal Strategy Coherent Levels Projection Follows Cover Matched
Winning HasWin keyAt Represents board'''.split()
s='import G8111Client\n\n'+''.join('#check '+ns+k+'\n' for k in checks)+'\n'+''.join('#print '+ns+k+'\n' for k in prints)+'\n'+''.join('#print axioms '+k+'\n' for k,_,_ in decl)
P('src/G8111Audit.lean').write_text(s)
print('declarations',len(decl),'theorems',sum(k=='theorem' for _,_,k in decl))
