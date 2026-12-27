from finish import *
names,defs=groups()
brief=lambda x:['Brief824.'+n for n in x.split()]
base=brief('ZF Inner nat real idx edge code eval I step tle cone ideal codedMap Corollary824 represented Abacus.computes Abacus.run Abacus.move Abacus.instruction Ordinary.eventually Ordinary.test Ordinary.closedIdeal Ordinary.assertion UnionCode.Borel UnionCode.ordinary UnionCode.plain UnionCode.valid UnionCode.functional UnionCode.deps UnionCode.accepts UnionCode.solves UnionCode.clause UnionCode.decode UnionCode.rows UnionCode.onBit UnionCode.unary Word.realMap Word.cylinder Word.allBasic')
frozen=brief('Ordinary.statement_iff Abacus.computes_iff Word.allBasic_iff internal_transfer Game.coded_selector_transfer Relative.real_code_inner_model Degree.degree_random_transfer')
public=['IU8111DC.TreeGame.Challenge.coded_board_determined','IU11121.Extension.presented_extension']
high=['IU824Pick.fixed_parameter','IU824Pick.selection_budget','IU824Pick.positive_piece']+['Brief824.Degree.'+n for n in 'positive_counterplay pointwise maximum_name generic_nor generic_real read_any_real uniform_reader generic_winner generic_defeat lift_defeat maximal_name_full large_domain inner_positive relative_games small_zf ideal_elementary zf_ideal function_of_ideals'.split()]
assert set(high)<=set(names)
def literal():
 t='set_option pp.explicit true\nset_option pp.proofs true\n'+heads('print',main)+heads('print axioms',main)+heads('print',['IU16410.Sets']+base)+heads('check',frozen+public+high)
 s=audit('Endpoint',t)
 print('endpoint',ax_status(s,main),flush=True)
 s=audit('Types',heads('print',defs)+heads('check',names))
 print('types',len(s),flush=True)
if __name__=='__main__':literal()
