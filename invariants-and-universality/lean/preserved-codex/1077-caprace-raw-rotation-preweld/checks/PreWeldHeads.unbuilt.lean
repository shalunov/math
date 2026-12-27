import IU1077NormalReadback
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open IU1077.Cap.Development.Incidence.Sewing
#print Pattern.NormalJoin
#print Pattern.IsBlockStart
#print Pattern.NormalCorner
#print Pattern.Follows
#print Pattern.Chain
#print Relation.EqvGen
#check @Relation.EqvGen.rel
#check @Relation.EqvGen.refl
#check @Relation.EqvGen.symm
#check @Relation.EqvGen.trans
#check @Pattern.Follows.toChain
#check @Pattern.pair_certificate
#check @Pattern.bank_some
#check @Pattern.normal_bank
#check @Pattern.normal_face
#check @Pattern.local_triangle_edge
#check @Pattern.normal_border
#check @Pattern.prev_rev
#check @Pattern.sigma_exterior
#check @Pattern.rho_apply
#check @Pattern.orbit_corner
#check @Pattern.orbit_eq_iff
#check @Pattern.joint_normal_form
#check @Pattern.repTag_eq_iff
