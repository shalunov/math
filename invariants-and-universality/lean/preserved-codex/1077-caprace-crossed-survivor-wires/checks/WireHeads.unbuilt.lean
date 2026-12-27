import IU1077ComponentReadback
import IU1077RouteReadback
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open IU1077.Cap.Development.Incidence.Sewing
#print Pattern.RawBank
#print Pattern.routeOcc
#print Pattern.routeWord
#check @Pattern.route_spec
#check @Pattern.Follows.last_occ
#check @Pattern.route_step_read
#check @Pattern.route_step_iff
#check @Pattern.Stroke.unique
#check @Pattern.Stroke.symm
#check @Pattern.site_free
#check @Pattern.pair_orientation
#check @Pattern.two_free_sites
#check @Pattern.component_sites
#check @Pattern.component_dichotomy
#check @Pattern.stage_read
#check @Pattern.returnWord_read
#check @List.get_of_mem
#check @List.Nodup.getElem_inj_iff
#check @List.getElem?_eq_some_iff
#check @List.idxOf_lt_length_of_mem
#check @List.getElem_idxOf
#check @Bool.xor
#check @Bool.not_not
