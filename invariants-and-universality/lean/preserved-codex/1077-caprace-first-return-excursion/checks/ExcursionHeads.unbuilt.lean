import IU1077OccurrenceReadback
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open IU1077.Cap.Development.Incidence.Sewing
#print Pattern.bankMate
#print Pattern.OccurrenceMove
#print Pattern.Follows
#check @Pattern.bank_partial
#check @Pattern.bank_some
#check @Pattern.bank_none
#check @Pattern.bank_defined
#check @Pattern.site_free
#check @Pattern.site_injective
#check @Pattern.rawMate_eq
#check @Pattern.rawMate_read
#check @Pattern.normal_bank
#check @Pattern.normalAfter_blockNext
#check @Pattern.pre_sigma
#check @Pattern.rho_apply
#check @Pattern.Chain.interior
#check @Pattern.Follows.toChain
#check @Pattern.pair_certificate
#check @Pattern.before_fibers
#check @Pattern.occurrence_presentation
#check @Function.iterate_succ_apply
#check @Function.iterate_succ_apply'
#check @List.getElem?_map
#check @List.getElem?_eq_some_iff
#check @List.Nodup.getElem_inj_iff
#check @List.mem_of_getElem?
#check @List.countP_cons
