import IU1077IncidenceFilling
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open IU1077.Cap.Development.Incidence
open IU1077.Cap.Development.Incidence.Sewing
#print Port
#print mate
#print Stitched
#check @Stitched.distinct
#check @Stitched.by_key
#check @Stitched.closed
#print Pattern.ports
#check @Pattern.sewn
#check @upstairs_glued
#check List.getElem?_append_left
#check List.getElem?_append_right
#check List.getElem?_eq_some_iff
#check List.getElem?_eq_getElem
#check List.getElem?_cons_succ
#check List.getElem?_cons_zero
#check List.Nodup.getElem_inj_iff
#check List.mem_iff_getElem
#check Quot.lift
#check Finite.of_surjective
