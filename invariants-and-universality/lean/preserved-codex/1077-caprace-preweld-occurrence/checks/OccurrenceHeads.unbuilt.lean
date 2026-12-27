import IU1077PreWeldReadback
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open IU1077.Cap.Development.Incidence.Sewing
#print Pattern.BlockIndex
#print Pattern.blockIndexEquiv
#print Pattern.RawOnly
#print Pattern.preClass
#print Pattern.RawStep
#check @Pattern.raw_total
#check @Pattern.Stroke.symm
#check @Pattern.Stroke.unique
#check @Pattern.normal_ends_ne_root
#check @Pattern.normal_face
#check @Pattern.normal_exterior
#check @Pattern.local_z_value
#check @Pattern.local_class_iff
#check @Pattern.local_rep_rear
#check @Pattern.local_equiv_class
#check @Pattern.preClass_eq
#check @Pattern.preClass_root
#check @Pattern.prev_next
#check @Pattern.next_prev
#check @Pattern.prev_rev
#check @Sigma.mk.inj
#check @Quot.eqvGen_exact
#check @Equiv.ofBijective
