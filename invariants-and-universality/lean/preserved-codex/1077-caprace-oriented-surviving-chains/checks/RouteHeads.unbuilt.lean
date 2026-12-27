import IU1077PageReadback
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open IU1077.Cap.Development.Incidence
open IU1077.Cap.Development.Incidence.Sewing
#print Pattern.Follows
#print Pattern.Stroke
#print Pattern.pageEnds
#print Pattern.OnPiece
#check @Pattern.pair_certificate
#check @Pattern.Follows.toChain
#check @Pattern.Stroke.symm
#check @Pattern.Stroke.unique
#check @Pattern.Chain.history
#check @Pattern.page_piece_readback
#check @Pattern.site_free
#check @Pattern.free_iff_site
#check @Pattern.bank_degree
#check @Pattern.matching
#check @List.Nodup.get_inj_iff
#check @List.get_of_mem
#check @List.getElem_cons_succ
#check @List.getElem_map
