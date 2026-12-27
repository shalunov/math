import IU1077RawTree
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open IU1077.Cap.Development.Incidence.Sewing
#print MarkedFace.contour
#print Pattern.ports
#check @Pattern.ports_noncrossing
#check @Pattern.functional
#check @Pattern.atSide_injective
#check @Pattern.pair_read
#check @Pattern.front_entry
#check @Pattern.rear_entry
#check @Pattern.end_entry
#check @Pattern.Weld.parallel
#check List.take_succ_eq_append_getElem
#check List.take_append_drop
#check List.getElem_reverse
#check List.getElem_zip
#check List.getElem?_append_right
#check List.getElem?_append_left
#check List.getElem?_eq_some_iff
#check Finite.surjective_of_injective
#check Finite.injective_iff_surjective
#check List.Nodup.length_le_card
#check List.getElem_map
#check List.getElem_reverse
#check List.getElem_mem
#check List.get_of_mem
#check List.getElem?_map
#check Fin.rev
#check Fin.rev_rev
